import PhysicsLab.Repair.PatchMarker

/-! A connected graph with cycle rank β has at most
    hβ distinct sites on simple cycles of length at most h. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {h : ℕ}

private def footprint (G : SimpleGraph V) (h : ℕ) (S : Finset V) : Prop :=
  ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length ≤ h ∧ p.support.toFinset = S

private lemma small {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    p.support.toFinset.card ≤ p.length := by
  have eq : p.support.toFinset = p.support.tail.toFinset := by
    ext v
    rw [List.mem_toFinset,List.mem_toFinset,p.mem_support_iff]
    exact ⟨fun a => a.elim (fun e => e.symm ▸ Walk.end_mem_tail_support hp.not_nil) id,
      Or.inr⟩
  rw [eq]
  exact (List.toFinset_card_le _).trans_eq (by simp)

private lemma avoid {x : V} {e : Sym2 V} {S : Finset V} (site : x ∈ e) (out : x ∉ S)
    (w : footprint G h S) : footprint (G.deleteEdges {e}) h S := by
  obtain ⟨v,p,hp,len,eq⟩ := w
  have he : ∀ f ∈ p.edges, f ∉ ({e} : Set (Sym2 V)) := by
    intro f hf same
    obtain rfl := Set.mem_singleton_iff.mp same
    apply out
    rw [← eq,List.mem_toFinset]
    exact Walk.mem_support_of_mem_edges hf site
  refine ⟨v,p.toDeleteEdges {e} he,Walk.IsCycle.toDeleteEdges G {e} hp he,?_,?_⟩
  · rw [Walk.toDeleteEdges,Walk.length_transfer]
    exact len
  · rw [Walk.toDeleteEdges,Walk.support_transfer]
    exact eq

variable [Fintype V]

private lemma family_bound (A : Finset (Finset V)) (conn : G.Connected)
    (w : ∀ S ∈ A, footprint G h S) :
    (A.biUnion id).card + h * Fintype.card V ≤ h * (G.edgeFinset.card + 1) := by
  induction A using Finset.induction_on generalizing G with
  | empty =>
    have count := conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at count
    simpa using Nat.mul_le_mul_left h count
  | @insert S A _ ih =>
    rw [biUnion_insert,id_eq]
    have rest : ∀ U ∈ A, footprint G h U := fun U hu => w U (mem_insert_of_mem hu)
    by_cases sub : S ⊆ A.biUnion id
    · rw [union_eq_right.mpr sub]
      exact ih conn rest
    obtain ⟨x,hx,unique⟩ := Finset.not_subset.mp sub
    obtain ⟨u,p,hp,len,eq⟩ := w S (mem_insert_self _ _)
    have bound := (small hp).trans len
    rw [eq] at bound
    rw [← eq,List.mem_toFinset] at hx
    obtain ⟨e,he,site⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hx
    have nb : ¬G.IsBridge e := fun h => h.notMem_edges_of_isCycle hp he
    have after := conn.preconnected.connected_deleteEdges_of_not_isBridge nb
    have survives (U) (hu : U ∈ A) : footprint (G.deleteEdges {e}) h U :=
      avoid site (fun mem => unique (mem_biUnion.mpr ⟨U,hu,mem⟩)) (rest U hu)
    have smaller := ih after survives
    have lt : G.deleteEdges {e} < G := by
      refine lt_of_le_not_ge (deleteEdges_le _) ?_
      intro back
      have mem := edgeSet_mono back (p.edges_subset_edgeSet he)
      rw [edgeSet_deleteEdges] at mem
      exact mem.2 rfl
    have less (F : SimpleGraph V) (hle : F < G) : F.edgeFinset.card + 1 ≤ G.edgeFinset.card :=
      card_lt_card (edgeFinset_strict_mono hle)
    have estimate := smaller.trans (Nat.mul_le_mul_left h (less _ lt))
    have size := card_union_le S (A.biUnion id)
    rw [Nat.mul_succ]
    omega

/-- Each root is counted once. The witness must be a simple cycle
    through the root, so an out-and-back traversal cannot qualify. -/
def shortCycleSites (G : SimpleGraph V) (h : ℕ) : Finset V :=
  univ.filter fun x => ∃ y, ∃ p : G.Walk y y, p.IsCycle ∧ p.length ≤ h ∧ x ∈ p.support

/-- The union of the sites on short simple cycles is controlled by the
    cycle rank, even if their edge sets overlap. -/
theorem cycle_cover (G : SimpleGraph V) (conn : G.Connected) (h : ℕ) :
    (shortCycleSites G h).card ≤ h * (G.edgeFinset.card + 1 - Fintype.card V) := by
  let A := univ.filter (footprint G h)
  have sub : shortCycleSites G h ⊆ A.biUnion id := by
    intro x hx
    obtain ⟨y,p,hp,len,site⟩ := (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨p.support.toFinset,mem_filter.mpr
      ⟨mem_univ _,y,p,hp,len,rfl⟩,?_⟩
    exact List.mem_toFinset.mpr site
  have count := family_bound (h := h) A conn (fun _ h => (mem_filter.mp h).2)
  apply (card_le_card sub).trans
  rw [Nat.mul_sub]
  omega

end
end PhysicsLab.Repair
