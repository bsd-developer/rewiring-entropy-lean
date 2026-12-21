import PhysicsLab.Repair.GraphEdits

/-! Minimize the edge count over networks accessible by
    actual edits inside a patch and at its outside neighbours. An adjacent
    pair in the patch can then have no common neighbour, even outside it. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} {G F : SimpleGraph V} {D : ℕ}

/-- The subgraph induced on the chosen sites must stay connected. -/
def Inside (S : Finset V) (G : SimpleGraph V) := (G.induce (S : Set V)).Connected

def Touches (S : Finset V) (G : SimpleGraph V) (x : V) := ∃ y ∈ S, G.Adj x y

variable [Fintype V]

/-- A restricted search among the F1 edits. Outside sites retain exactly
    their outside contacts and whether they touch the patch. The number
    of contacts at each outside site may only decrease or stay constant. -/
structure PatchStep (S : Finset V) (X Y : Network V C D) : Prop where
  color : X.val.2 = Y.val.2
  edit : Edit X.val.1 Y.val.1
  inside : Inside S Y.val.1
  outside : ∀ x ∉ S, ∀ y ∉ S, X.val.1.Adj x y ↔ Y.val.1.Adj x y
  touches : ∀ x ∉ S, Touches S X.val.1 x ↔ Touches S Y.val.1 x
  degree : ∀ x ∉ S, Y.val.1.degree x ≤ X.val.1.degree x

abbrev PatchReach (S : Finset V) : Network V C D → Network V C D → Prop :=
  Relation.ReflTransGen (PatchStep S)

/-- Minimize over the reachable networks, including the starting network. -/
structure PatchMin (S : Finset V) (X Y : Network V C D) : Prop where
  reach : PatchReach S X Y
  least : ∀ Z, PatchReach S X Z → Y.val.1.edgeFinset.card ≤ Z.val.1.edgeFinset.card

def NoShared (S : Finset V) (G : SimpleGraph V) : Prop :=
  ∀ b ∈ S, ∀ z ∈ S, G.Adj b z → ∀ x, G.Adj b x → ¬ G.Adj z x

omit [Fintype V] in
private lemma detour (conn : G.Connected) (z : V)
    (cover : ∀ u v, G.Adj u v → F.Adj u v ∨ (F.Adj u z ∧ F.Adj z v)) :
    F.Connected := by
  have := conn.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := conn u v
  induction p with
  | nil => exact .refl _
  | cons h _ ih =>
    rcases cover _ _ h with a | ⟨a,c⟩
    · exact a.reachable.trans ih
    · exact a.reachable.trans (c.reachable.trans ih)

private lemma drop_shared (S : Finset V) (X : Network V C D) (hc : Inside S X.val.1)
    {b z x : V} (hb : b ∈ S) (hz : z ∈ S)
    (bz : X.val.1.Adj b z) (bx : X.val.1.Adj b x) (zx : X.val.1.Adj z x) :
    ∃ Y, PatchStep S X Y ∧ Y.val.1.edgeFinset.card < X.val.1.edgeFinset.card := by
  let G := X.val.1
  obtain ⟨F,hF⟩ : ∃ F, F = G.deleteEdges {s(b,x)} := ⟨_,rfl⟩
  have row (u v : V) : F.Adj u v ↔ G.Adj u v ∧ s(u,v) ≠ s(b,x) :=
    by rw [hF,deleteEdges_adj]; rfl
  have keep₁ : F.Adj b z := (row _ _).mpr ⟨bz,by simp [zx.ne,bx.ne]⟩
  have keep₂ : F.Adj z x := (row _ _).mpr ⟨zx,by simp [bz.ne.symm,zx.ne]⟩
  have cover (u v : V) (h : G.Adj u v) : F.Adj u v ∨ (F.Adj u z ∧ F.Adj z v) := by
    by_cases e : s(u,v) = s(b,x)
    · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inr ⟨keep₁,keep₂⟩
      · exact .inr ⟨keep₂.symm,keep₁.symm⟩
    exact .inl ((row _ _).mpr ⟨h,e⟩)
  have conn := detour X.property.1 z cover
  have inside : Inside S F := detour hc ⟨z,hz⟩ fun u v h => cover u.val v.val h
  have sub : F ≤ G := by rw [hF]; exact deleteEdges_le _
  have lt : F < G := lt_of_le_not_ge sub fun h => ((row _ _).mp (h bx)).2 rfl
  have deg (u : V) : F.degree u ≤ G.degree u := degree_le_of_le sub
  let Y : Network V C D := ⟨(F,X.val.2),conn,fun u => (deg u).trans (X.property.2 u)⟩
  have move : Triangle G F b z x := by
    refine ⟨by simp [bz.ne,bx.ne,zx.ne],bz.symm,zx,keep₁.symm,keep₂,Or.inr ⟨?_,?_⟩⟩
    · rw [Set.union_empty,hF]
      exact edgeSet_deleteEdges _
    · have mem : s(b,x) ∈ G.edgeSet := bx
      rw [hF,Set.sdiff_empty,edgeSet_deleteEdges]
      ext e
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
      grind only
  refine ⟨Y,⟨rfl,.inr (.inr ⟨b,z,x,move⟩),inside,?_,?_,fun u _ => deg u⟩,
    card_lt_card (edgeFinset_strict_mono lt)⟩
  · intro u hu v hv
    change G.Adj u v ↔ F.Adj u v
    rw [row]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
  · intro u _
    constructor
    · rintro ⟨v,hv,h⟩
      rcases cover u v h with a | ⟨a,_⟩
      · exact ⟨v,hv,a⟩
      · exact ⟨z,hz,a⟩
    · rintro ⟨v,hv,h⟩
      exact ⟨v,hv,sub h⟩

/-- An edge minimum exists in the restricted search. Every minimum
    has a connected interior with no triangle on an interior bond.
    The third site of the triangle need not be in the patch. -/
theorem patch_minimum (S : Finset V) (X : Network V C D) (hc : Inside S X.val.1) :
    (∃ Y, PatchMin S X Y) ∧
    ∀ Y, PatchMin S X Y → Inside S Y.val.1 ∧ NoShared S Y.val.1 := by
  constructor
  · have h : ∃ n : ℕ, ∃ Y, PatchReach S X Y ∧ Y.val.1.edgeFinset.card = n :=
      ⟨_,X,.refl,rfl⟩
    obtain ⟨Y,path,eq⟩ := Nat.find_spec h
    refine ⟨Y,path,fun Z hz => ?_⟩
    rw [eq]
    exact Nat.find_min' h ⟨Z,hz,rfl⟩
  intro Y hY
  have inside : Inside S Y.val.1 := by
    rcases hY.reach.cases_tail with rfl | ⟨_,_,step⟩
    · exact hc
    · exact step.inside
  refine ⟨inside,?_⟩
  intro b hb z hz bz x bx zx
  obtain ⟨Z,step,lt⟩ := drop_shared S Y inside hb hz bz bx zx
  exact (not_lt.mpr (hY.least Z (hY.reach.tail step))) lt

end
end PhysicsLab.Repair
