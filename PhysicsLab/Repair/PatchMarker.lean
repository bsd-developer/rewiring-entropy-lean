import PhysicsLab.Repair.PatchLine
import PhysicsLab.Repair.MarkerPairs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Use the vacancy and internal cycle budget to produce
    a pendant marker by actual F1 moves inside a connected patch. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} {S : Finset V} {G : SimpleGraph V} {p : ℕ → V} {L D : ℕ}

private def contacts (S : Finset V) (G : SimpleGraph V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

variable [Fintype V] {X Y : Network V C D}

/-- All missing contacts in S, counting one vacancy per unused slot. -/
def patchVacancies (S : Finset V) (X : Network V C D) : ℕ :=
  ∑ x ∈ S, (D - X.val.1.degree x)

/-- The cycle rank of the connected induced patch. The subtraction comes last. -/
def patchRank (S : Finset V) (G : SimpleGraph V) : ℕ :=
  (G.induce (S : Set V)).edgeFinset.card + 1 - S.card

private def boundary (S : Finset V) (G : SimpleGraph V) :=
  ∑ x ∈ S, contacts Sᶜ G x

private lemma split_degree (S : Finset V) (G : SimpleGraph V) (x : V) :
    contacts S G x + contacts Sᶜ G x = G.degree x := by
  unfold contacts
  rw [card_filter,card_filter,sum_add_sum_compl,← card_filter,← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

private lemma boundary_other (S : Finset V) (G : SimpleGraph V) :
    boundary S G = ∑ y ∈ Sᶜ, contacts S G y := by
  simp only [boundary,contacts,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show G.Adj x y ↔ G.Adj y x from ⟨Adj.symm,Adj.symm⟩]

private lemma boundary_mono (r : PatchReach S X Y) :
    boundary S Y.val.1 ≤ boundary S X.val.1 := by
  rw [boundary_other,boundary_other]
  induction r with
  | refl => exact le_rfl
  | @tail Z W _ step ih =>
    refine le_trans (sum_le_sum ?_) ih
    intro y hy
    have out := mem_compl.mp hy
    have d := step.degree y out
    have e : contacts Sᶜ Z.val.1 y = contacts Sᶜ W.val.1 y := by
      unfold contacts
      rw [filter_congr (fun z hz => step.outside y out z (mem_compl.mp hz))]
    have := split_degree S Z.val.1 y
    have := split_degree S W.val.1 y
    omega

private lemma inner_sum (S : Finset V) (G : SimpleGraph V) :
    ∑ x ∈ S, contacts S G x = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges,
    sum_subtype S (p := fun x => x ∈ (S : Set V)) (fun _ => Iff.rfl)]
  refine sum_congr rfl ?_
  intro v _
  have e := congrArg Finset.card
    (map_neighborFinset_induce (G := G) (s := (S : Set V)) v)
  rw [card_map] at e
  rw [← card_neighborFinset_eq_degree]
  convert e.symm using 1
  · unfold contacts
    congr 1
    ext u
    simp [and_comm]
  · congr 2
    exact Subsingleton.elim _ _

private lemma capacity (S : Finset V) (X : Network V C D) :
    patchVacancies S X + (∑ x ∈ S, contacts S X.val.1 x) + boundary S X.val.1 =
      S.card * D := by
  rw [patchVacancies,boundary,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ S, D := by
      refine sum_congr rfl ?_
      intro x _
      rw [add_assoc,split_degree,Nat.sub_add_cancel (X.property.2 x)]
    _ = _ := by simp

private lemma initial_capacity (hc : Inside S X.val.1) :
    patchVacancies S X + 2 * patchRank S X.val.1 + 2 * S.card + boundary S X.val.1 =
      S.card * D + 2 := by
  have count := capacity S X
  rw [inner_sum] at count
  have conn : (X.val.1.induce (S : Set V)).Connected := hc
  have h := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at h
  have size : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [size] at h
  unfold patchRank
  omega

omit [Fintype V] in
private lemma line_sum (a : PatchLine S G p L) (f : V → ℕ) :
    (∑ i ∈ range (L+1), f (p i)) = ∑ x ∈ S, f x := by
  refine sum_bij (fun i _ => p i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact a.mem _ (Nat.le_of_lt_succ (mem_range.mp hi))
  · intro i hi j hj eq
    exact a.inj (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) eq
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := a.onto _ hx
    exact ⟨i,mem_range.mpr (by omega),rfl⟩

omit [Fintype V] in
private lemma line_cap (a : PatchLine S G p L) (i : ℕ) (hi : i ≤ L) :
    contacts S G (p i) + (if i = L then 1 else 0) ≤ 2 := by
  have sub : (S.filter (G.Adj (p i))) ⊆ {p (i-1),p (i+1)} := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨j,hj,rfl⟩ := a.onto y hy
    rcases a.consecutive _ _ hi hj e with h | h
    · rw [h]; simp
    · rw [show i-1 = j by omega]; simp
  unfold contacts
  split
  · rename_i eq
    have last : (S.filter (G.Adj (p i))) ⊆ {p (i-1)} := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      obtain ⟨j,hj,rfl⟩ := a.onto y hy
      have := a.consecutive _ _ hi hj e
      rw [show i-1 = j by omega]; simp
    have := card_le_card last
    rw [card_singleton] at this
    omega
  · have := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_singleton] at this
    omega

private lemma outside_pos (S : Finset V) (G : SimpleGraph V) (x : V) :
    0 < contacts Sᶜ G x ↔ ∃ y ∉ S, G.Adj x y := by
  simp [contacts,card_pos,Finset.Nonempty]

private lemma line_full (hD : 3 ≤ D) (a : PatchLine S G p L) (i : ℕ) (hi : i ≤ L)
    (full : G.degree (p i) = D) : 0 < contacts Sᶜ G (p i) := by
  have := line_cap a i hi
  have := split_degree S G (p i)
  omega

private def moment (p : ℕ → V) (L : ℕ) (G : SimpleGraph V) :=
  ∑ i ∈ range (L+1), i * G.degree (p i)

private lemma heavy (Y : Network V C D) (hy : PatchMin S X Y) (a : PatchLine S Y.val.1 p L) :
    ∃ W, PatchMin S X W ∧ PatchLine S W.val.1 p L ∧
      ∀ Z, PatchMin S X Z → PatchLine S Z.val.1 p L →
        moment p L Z.val.1 ≤ moment p L W.val.1 := by
  let P (m : ℕ) := ∃ W, PatchMin S X W ∧ PatchLine S W.val.1 p L ∧ moment p L W.val.1 = m
  let cap := ∑ i ∈ range (L+1), i * D
  have bound (W : Network V C D) : moment p L W.val.1 ≤ cap :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (W.property.2 _)
  have initial : P (moment p L Y.val.1) := ⟨Y,hy,a,rfl⟩
  obtain ⟨W,hw,line,eq⟩ := Nat.findGreatest_spec (bound Y) initial
  refine ⟨W,hw,line,fun Z hz az => ?_⟩
  rw [eq]
  exact Nat.le_findGreatest (bound Z) (show P _ from ⟨Z,hz,az,rfl⟩)

private lemma raise (a : PatchLine S G p L) {F : SimpleGraph V} {i : ℕ} (hi : i < L)
    (left : F.degree (p i) + 1 = G.degree (p i))
    (right : F.degree (p (i+1)) = G.degree (p (i+1)) + 1)
    (same : ∀ y, y ≠ p i → y ≠ p (i+1) → F.degree y = G.degree y) :
    moment p L F > moment p L G := by
  have eq : (∑ j ∈ range (L+1), (j * F.degree (p j) + if j = i then i else 0)) =
      ∑ j ∈ range (L+1), (j * G.degree (p j) + if j = i+1 then i+1 else 0) := by
    refine sum_congr rfl ?_
    intro j hj
    have jl := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases l : j = i
    · subst j
      simp [← left,mul_add]
    by_cases r : j = i+1
    · subst j
      simp [right,mul_add]
    have e := same (p j) (fun e => l (a.inj jl hi.le e)) (fun e => r (a.inj jl hi e))
    simp [l,r,e]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq'] at eq
  simp only [mem_range,show i < L+1 by omega,show i+1 < L+1 by omega,ite_true] at eq
  unfold moment
  omega

omit [Fintype V] in
private lemma same_line (a : PatchLine S G p L) {F : SimpleGraph V} {x b r : V}
    (hx : x ∉ S) (s : Slide G F x b r) : PatchLine S F p L := by
  have eq (i j) (hi : i ≤ L) (hj : j ≤ L) : F.Adj (p i) (p j) ↔ G.Adj (p i) (p j) := by
    have e : p i ≠ x := fun h => hx (h ▸ a.mem i hi)
    have f : p j ≠ x := fun h => hx (h ▸ a.mem j hj)
    rw [← mem_edgeSet,s.2.2.2.1]
    simp [e,f]
  exact ⟨⟨a.mem,a.inj,fun i hi => (eq _ _ hi.le hi).mpr (a.bond _ hi)⟩,a.onto,
    fun i j hi hj h => a.consecutive _ _ hi hj ((eq _ _ hi hj).mp h),a.size⟩

private lemma forces_full (hD : 3 ≤ D) (hc : Inside S X.val.1) (hy : PatchMin S X Y)
    (a : PatchLine S Y.val.1 p L) (best : ∀ Z, PatchMin S X Z → PatchLine S Z.val.1 p L →
      moment p L Z.val.1 ≤ moment p L Y.val.1)
    (i : ℕ) (hi : i < L) (ext : 0 < contacts Sᶜ Y.val.1 (p i)) :
    Y.val.1.degree (p (i+1)) = D := by
  by_contra ne
  have lt := lt_of_le_of_ne (Y.property.2 _) ne
  obtain ⟨x,hx,e⟩ := (outside_pos _ _ _).mp ext
  have xr : x ≠ p (i+1) := fun eq => hx (eq.symm ▸ a.mem _ hi)
  obtain ⟨Z,_,hz,_,_,vac,_⟩ := advance_attachment hD S X Y hc hy
    (a.mem _ hi.le) (a.mem _ hi) (a.bond _ hi) e xr {p i} (by simp) (by simp)
  obtain ⟨s,l,d,o⟩ := vac lt
  exact (not_lt.mpr (best Z hz (same_line a hx s))) (raise a hi l d o)

private lemma clear (hD : 3 ≤ D) (hc : Inside S X.val.1) (hy : PatchMin S X Y)
    (a : PatchLine S Y.val.1 p L) (best : ∀ Z, PatchMin S X Z → PatchLine S Z.val.1 p L →
      moment p L Z.val.1 ≤ moment p L Y.val.1) (hl : 3 ≤ L)
    (budget : 3*D-5 ≤ patchVacancies S X + 2 * patchRank S X.val.1) :
    ∀ i, i ≤ 2 → ∀ y, Y.val.1.Adj (p i) y → y ∈ S := by
  intro i hi y e
  by_contra out
  let f := fun j => contacts Sᶜ Y.val.1 (p j)
  have pos : 0 < f i := (outside_pos _ _ _).mpr ⟨y,out,e⟩
  have prop (j : ℕ) (ij : i ≤ j) (jl : j ≤ L) : 0 < f j := by
    induction j,ij using Nat.le_induction with
    | base => exact pos
    | succ k ik ih =>
      exact line_full hD a _ jl
        (forces_full hD hc hy a best _ jl (ih (by omega)))
  have head : 0 < ∑ j ∈ range 3, f j :=
    lt_of_lt_of_le pos (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega)))
  have tail : ∑ j ∈ range (L-2), (D + if j = L-3 then 1 else 0) ≤
      ∑ j ∈ range (L-2), (f (3+j) + 2) := by
    refine sum_le_sum ?_
    intro j hj
    rw [mem_range] at hj
    have full := forces_full hD hc hy a best (2+j) (by omega)
      (prop _ (by omega) (by omega))
    rw [show 2+j+1 = 3+j by omega] at full
    have cap := line_cap a (3+j) (by omega)
    have deg := split_degree S Y.val.1 (p (3+j))
    unfold f
    split_ifs at * <;> omega
  simp only [sum_add_distrib,sum_ite_eq',mem_range,show L-3 < L-2 by omega,
    ite_true,sum_const,card_range,smul_eq_mul] at tail
  have size := initial_capacity hc
  rw [a.size,Nat.succ_mul L D] at size
  have bound := boundary_mono hy.reach
  rw [boundary,← line_sum a (contacts Sᶜ Y.val.1),show L+1 = 3+(L-2) by omega,
    sum_range_add] at bound
  change (∑ j ∈ range 3, f j) + (∑ j ∈ range (L-2), f (3+j)) ≤ boundary S X.val.1 at bound
  rw [Nat.sub_mul] at tail
  omega

private lemma close_head (hD : 3 ≤ D) (oldin : Inside S Y.val.1) (a : PatchLine S Y.val.1 p L)
    (hl : 3 ≤ L) (clean : ∀ i, i ≤ 2 → ∀ y, Y.val.1.Adj (p i) y → y ∈ S) :
    ∃ Z, PatchStep S Y Z ∧ p 2 ∈ markerSites Z := by
  let G := Y.val.1
  have ne (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (ij : i ≠ j) : p i ≠ p j :=
    fun h => ij (a.inj (hi.trans hl) (hj.trans hl) h)
  have n01 := ne 0 1 (by decide) (by decide) (by decide)
  have n02 := ne 0 2 (by decide) (by decide) (by decide)
  have n03 := ne 0 3 (by decide) (by decide) (by decide)
  have n12 := ne 1 2 (by decide) (by decide) (by decide)
  have n13 := ne 1 3 (by decide) (by decide) (by decide)
  have n23 := ne 2 3 (by decide) (by decide) (by decide)
  have e01 : G.Adj (p 0) (p 1) := a.bond 0 (by omega)
  have e12 : G.Adj (p 1) (p 2) := a.bond 1 (by omega)
  have e23 : G.Adj (p 2) (p 3) := a.bond 2 (by omega)
  have g0 (v) : G.Adj (p 0) v ↔ v = p 1 := by
    refine ⟨fun e => ?_,fun eq => eq.symm ▸ e01⟩
    obtain ⟨j,hj,rfl⟩ := a.onto v (clean 0 (by decide) _ e)
    have := a.consecutive 0 j (by omega) hj e
    exact congrArg p (by omega)
  have g1 (v) : G.Adj (p 1) v ↔ v = p 0 ∨ v = p 2 := by
    constructor
    · intro e
      obtain ⟨j,hj,rfl⟩ := a.onto v (clean 1 (by decide) _ e)
      have := a.consecutive 1 j (by omega) hj e
      rcases (show j = 0 ∨ j = 2 by omega) with rfl | rfl <;> simp
    · rintro (rfl|rfl)
      · exact e01.symm
      · exact e12
  have g2 (v) : G.Adj (p 2) v ↔ v = p 1 ∨ v = p 3 := by
    constructor
    · intro e
      obtain ⟨j,hj,rfl⟩ := a.onto v (clean 2 (by decide) _ e)
      have := a.consecutive 2 j (by omega) hj e
      rcases (show j = 1 ∨ j = 3 by omega) with rfl | rfl <;> simp
    · rintro (rfl|rfl)
      · exact e12.symm
      · exact e23
  obtain ⟨F,hf⟩ : ∃ F, F = G ⊔ edge (p 0) (p 2) := ⟨_,rfl⟩
  have sub : G ≤ F := by rw [hf]; exact le_sup_left
  have row (v w) : F.Adj v w ↔ G.Adj v w ∨
      (v = p 0 ∧ w = p 2 ∨ v = p 2 ∧ w = p 0) := by
    rw [hf,sup_adj,edge_adj]
    grind only
  have side {v} (h0 : v ≠ p 0) (h2 : v ≠ p 2) (w) : F.Adj v w ↔ G.Adj v w := by
    simp [row,h0,h2]
  have f0 (v) : F.Adj (p 0) v ↔ v = p 2 ∨ v = p 1 := by
    rw [row,g0]; grind only
  have f2 (v) : F.Adj (p 2) v ↔ v = p 0 ∨ v = p 1 ∨ v = p 3 := by
    rw [row,g2]; grind only
  have deg {v} (h0 : v ≠ p 0) (h2 : v ≠ p 2) : F.degree v = G.degree v := by
    have eq : F.neighborFinset v = G.neighborFinset v := by
      ext w
      rw [mem_neighborFinset,mem_neighborFinset,side h0 h2]
    rw [← card_neighborFinset_eq_degree,eq,card_neighborFinset_eq_degree]
  have cap (v) : F.degree v ≤ D := by
    by_cases h0 : v = p 0
    · subst v
      have e : F.neighborFinset (p 0) = {p 2,p 1} := by ext; simp [f0]
      rw [← card_neighborFinset_eq_degree,e]
      exact (card_insert_le _ _).trans (by simp; omega)
    by_cases h2 : v = p 2
    · subst v
      have e : F.neighborFinset (p 2) = {p 0,p 1,p 3} := by ext; simp [f2]
      rw [← card_neighborFinset_eq_degree,e]
      have := card_insert_le (p 0) ({p 1,p 3} : Finset V)
      have := card_insert_le (p 1) ({p 3} : Finset V)
      rw [card_singleton] at this
      omega
    rw [deg h0 h2]
    exact Y.property.2 v
  have newin : Inside S F := Connected.mono (fun _ _ h => sub h) oldin
  let Z : Network V C D := ⟨(F,Y.val.2),Y.property.1.mono sub,cap⟩
  have change : Change G F ∅ {s(p 0,p 2)} := by
    have fresh : s(p 0,p 2) ∉ G.edgeSet := fun e => n12 ((g0 _).mp e).symm
    rw [Change,hf,edgeSet_sup,edgeSet_edge_of_ne n02,Set.sdiff_empty,Set.union_empty]
    refine ⟨rfl,?_⟩
    ext e
    simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
    grind only
  have adj : Triangle G F (p 0) (p 1) (p 2) :=
    ⟨by simp [n01,n02,n12],e01.symm,e12,sub e01.symm,sub e12,.inl change⟩
  have out {v} (hv : v ∉ S) : v ≠ p 0 ∧ v ≠ p 2 :=
    ⟨fun e => hv (e.symm ▸ a.mem 0 (by omega)),fun e => hv (e.symm ▸ a.mem 2 (by omega))⟩
  refine ⟨Z,⟨rfl,.inr (.inr ⟨_,_,_,adj⟩),newin,
    fun _ hv w _ => (side (out hv).1 (out hv).2 w).symm,?_,
    fun _ hv => (deg (out hv).1 (out hv).2).le⟩,?_⟩
  · intro v hv
    exact ⟨fun ⟨u,hu,e⟩ => ⟨u,hu,sub e⟩,
      fun ⟨u,hu,e⟩ => ⟨u,hu,(side (out hv).1 (out hv).2 _).mp e⟩⟩
  · refine mem_filter.mpr ⟨mem_univ _,⟨p 0,p 1,p 3⟩,?_,f2,f0,?_⟩
    · simp [n02.symm,n12.symm,n23,n01,n03,n13]
    · intro w
      change F.Adj (p 1) w ↔ w = p 2 ∨ w = p 0
      rw [side n01.symm n12,g1,or_comm]

/-- The F4 vacancy and cycle-rank threshold suffices for a sequence of
    permitted local edits from X to a marker centred inside S. -/
theorem patch_marker (hD : 3 ≤ D) (S : Finset V) (X : Network V C D)
    (hc : Inside S X.val.1) (hm : 4 ≤ S.card)
    (budget : 3*D-5 ≤ patchVacancies S X + 2 * patchRank S X.val.1) :
    ∃ Z b, PatchReach S X Z ∧ b ∈ S ∧ b ∈ markerSites Z := by
  obtain ⟨Y,p,L,hy,a⟩ := patch_line hD S X hc
  obtain ⟨W,hw,line,best⟩ := heavy Y hy a
  have hl : 3 ≤ L := by rw [a.size] at hm; omega
  have inside := ((patch_minimum S X hc).2 W hw).1
  obtain ⟨Z,step,mark⟩ := close_head hD inside line hl (clear hD hc hw line best hl budget)
  exact ⟨Z,p 2,hw.reach.tail step,line.mem 2 (by omega),mark⟩

end
end PhysicsLab.Repair
