import PhysicsLab.Repair.PathFlux
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Count graph transitions for the exit bound in F2.
    A channel is a pair of coloured networks, not a choice of witness. -/

namespace PhysicsLab.Repair

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*}

/-- For disjoint deletion and insertion sets the two equalities ensure
    that every old edge was present and every insertion is fresh. -/
def Change (G F : SimpleGraph V) (drop add : Set (Sym2 V)) : Prop :=
  F.edgeSet = (G.edgeSet \ drop) ∪ add ∧ G.edgeSet = (F.edgeSet \ add) ∪ drop

def Exchange (G F : SimpleGraph V) (l b r t : V) : Prop :=
  [l,b,r,t].Nodup ∧ G.Adj b r ∧ F.Adj b r ∧
    Change G F {s(l,b),s(t,r)} {s(l,r),s(t,b)}

def Slide (G F : SimpleGraph V) (l b r : V) : Prop :=
  [l,b,r].Nodup ∧ G.Adj b r ∧ F.Adj b r ∧ Change G F {s(l,b)} {s(l,r)}

def Triangle (G F : SimpleGraph V) (l b r : V) : Prop :=
  [l,b,r].Nodup ∧ G.Adj b l ∧ G.Adj b r ∧ F.Adj b l ∧ F.Adj b r ∧
    (Change G F ∅ {s(l,r)} ∨ Change G F {s(l,r)} ∅)

def Edit (G F : SimpleGraph V) : Prop :=
  (∃ l b r t, Exchange G F l b r t) ∨
  (∃ l b r, Slide G F l b r) ∨ (∃ l b r, Triangle G F l b r)

private lemma edit_reverse {G F : SimpleGraph V} (h : Edit G F) : Edit F G := by
  rcases h with ⟨l,b,r,t,nd,hg,hf,hc⟩ | ⟨l,b,r,nd,hg,hf,hc⟩ |
    ⟨l,b,r,nd,gl,gr,fl,fr,hc⟩
  · refine Or.inl ⟨l,r,b,t,?_,hf.symm,hg.symm,hc.2,hc.1⟩
    simp at nd ⊢
    grind
  · refine Or.inr (Or.inl ⟨l,r,b,?_,hf.symm,hg.symm,hc.2,hc.1⟩)
    simp at nd ⊢
    grind
  · refine Or.inr (Or.inr ⟨l,b,r,nd,fl,fr,gl,gr,?_⟩)
    exact hc.elim (fun hc => Or.inr ⟨hc.2,hc.1⟩) (fun hc => Or.inl ⟨hc.2,hc.1⟩)

variable (V C : Type*) [Fintype V] (D : ℕ)

/-- Every connected simple graph under the cap with every vertex colouring.
    Use Unit for uncoloured networks. -/
abbrev Network := {p : SimpleGraph V × (V → C) //
  p.1.Connected ∧ ∀ x, p.1.degree x ≤ D}

abbrev Move := {p : Network V C D × Network V C D //
  p.1.val.2 = p.2.val.2 ∧ Edit p.1.val.1 p.2.val.1}

variable {V C D}

def reverseMove (e : Move V C D) : Move V C D :=
  ⟨e.val.swap, e.property.1.symm, edit_reverse e.property.2⟩

def graphChannels (q : Move V C D → ℝ) (hq : ∀ e, 0 < q e) :
    Channels (Network V C D) (Move V C D) where
  src e := e.val.1
  rev := ⟨reverseMove, reverseMove, fun _ => rfl, fun _ => rfl⟩
  reverse_reverse _ := rfl
  rate := q
  positive := hq

private def proposals (G : SimpleGraph V) (b r l t : V) : Finset (Set (Sym2 V)) :=
  {(G.edgeSet \ {s(l,b),s(t,r)}) ∪ {s(l,r),s(t,b)},
   (G.edgeSet \ {s(l,b)}) ∪ {s(l,r)},
   (G.edgeSet \ ∅) ∪ {s(l,r)},
   (G.edgeSet \ {s(l,r)}) ∪ ∅}

private def catalog (G : SimpleGraph V) :=
  Finset.univ.biUnion fun b => (G.neighborFinset b).biUnion fun r =>
    (G.neighborFinset b).biUnion fun l =>
      (insert r (G.neighborFinset r)).biUnion (proposals G b r l)

private lemma covers {G F : SimpleGraph V} (h : Edit G F) : F.edgeSet ∈ catalog G := by
  have key {b r l t} (br : G.Adj b r) (bl : G.Adj b l) (rt : t = r ∨ G.Adj r t)
      (hc : F.edgeSet ∈ proposals G b r l t) : F.edgeSet ∈ catalog G := by
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨r,(G.mem_neighborFinset _ _).mpr br,Finset.mem_biUnion.mpr
        ⟨l,(G.mem_neighborFinset _ _).mpr bl,Finset.mem_biUnion.mpr ⟨t,?_,hc⟩⟩⟩⟩
    simpa only [Finset.mem_insert, mem_neighborFinset] using rt
  rcases h with ⟨l,b,r,t,_,br,_,hc⟩ | ⟨l,b,r,_,br,_,hc⟩ |
    ⟨l,b,r,_,bl,br,_,_,hc⟩
  · have lb : G.Adj l b := (G.mem_edgeSet).mp (by rw [hc.2]; simp)
    have tr : G.Adj t r := (G.mem_edgeSet).mp (by rw [hc.2]; simp)
    apply key br lb.symm (.inr tr.symm)
    simp only [proposals, Finset.mem_insert, Finset.mem_singleton]
    exact .inl hc.1
  · have lb : G.Adj l b := (G.mem_edgeSet).mp (by rw [hc.2]; simp)
    apply key br lb.symm (.inl rfl)
    simp only [proposals, Finset.mem_insert, Finset.mem_singleton]
    exact .inr (.inl hc.1)
  · apply key br bl (.inl rfl)
    simp only [proposals, Finset.mem_insert, Finset.mem_singleton]
    exact .inr (.inr (hc.imp And.left And.left))

private lemma catalog_bound (G : SimpleGraph V) (cap : ∀ x, G.degree x ≤ D) :
    (catalog G).card ≤ Fintype.card V * (D * (D * ((D + 1) * 4))) := by
  have nb (x : V) : (G.neighborFinset x).card ≤ D := by
    rw [card_neighborFinset_eq_degree]; exact cap x
  rw [← Finset.card_univ]
  apply Finset.card_biUnion_le_card_mul
  intro b _
  apply le_trans _ (Nat.mul_le_mul_right _ (nb b))
  apply Finset.card_biUnion_le_card_mul
  intro r _
  apply le_trans _ (Nat.mul_le_mul_right _ (nb b))
  apply Finset.card_biUnion_le_card_mul
  intro l _
  have nt : (insert r (G.neighborFinset r)).card ≤ D + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (nb r) 1)
  apply le_trans _ (Nat.mul_le_mul_right _ nt)
  apply Finset.card_biUnion_le_card_mul
  intro t _
  unfold proposals
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  simp

variable [Fintype C]

/-- Linear exit budget for the actual edits with a summed positive rate per
    distinct ordered pair of states. Locality of the rates is not used here. -/
theorem graph_exit_bound (q : Move V C D → ℝ) (hq : ∀ e, 0 < q e)
    {U : ℝ} (hU : 0 ≤ U) (hu : ∀ e, q e ≤ U) (x : Network V C D) :
    (∑ e, if (graphChannels q hq).src e = x then (graphChannels q hq).rate e else 0)
      ≤ 4 * U * D^2 * (D + 1) * Fintype.card V := by
  let T := Finset.univ.filter (fun e : Move V C D => e.val.1 = x)
  let code := fun e : Move V C D => e.val.2.val.1.edgeSet
  have hx {e} (he : e ∈ T) : e.val.1 = x := (Finset.mem_filter.mp he).2
  have cov : Set.MapsTo code (↑T : Set (Move V C D)) ↑(catalog x.val.1) := by
    intro e he
    apply covers
    rw [← hx he]
    exact e.property.2
  have inj : Set.InjOn code (↑T : Set (Move V C D)) := by
    intro e he f hf h
    have hsrc := (hx he).trans (hx hf).symm
    refine Subtype.ext (Prod.ext hsrc (Subtype.ext (Prod.ext (edgeSet_injective h) ?_)))
    rw [← e.property.1, ← f.property.1, hsrc]
  have hn := (Finset.card_le_card_of_injOn code cov inj).trans
    (catalog_bound _ x.property.2)
  change (∑ e : Move V C D, if e.val.1 = x then q e else 0) ≤ _
  rw [← Finset.sum_filter]
  apply (Finset.sum_le_card_nsmul T q U (fun e _ => hu e)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) hU).trans
  push_cast
  exact le_of_eq (by ring)

end
end PhysicsLab.Repair
