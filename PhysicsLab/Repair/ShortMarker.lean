import PhysicsLab.Repair.PatchMarker

/-! A shortest permitted path to a marker cannot repeat a
    source state. Only the patch and its outside neighbours can vary. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} [Fintype V] {D : ℕ} {S T : Finset V}
  {X Y Z : Network V C D} {l : List (Move V C D)}

/-- The original patch and every site having a contact into it. -/
def patchZone (S : Finset V) (X : Network V C D) : Finset V :=
  S ∪ S.biUnion (fun x => X.val.1.neighborFinset x)

def SameOutside (T : Finset V) (X Y : Network V C D) : Prop :=
  X.val.2 = Y.val.2 ∧ ∀ u ∉ T, ∀ v, X.val.1.Adj u v ↔ Y.val.1.Adj u v

/-- Information available when inspecting a state along a route.
    The zone can be computed in that state even if attachments moved. -/
structure Located (S : Finset V) (X Y : Network V C D) : Prop where
  inside : Inside S Y.val.1
  zone : patchZone S X = patchZone S Y
  outside : SameOutside (patchZone S X) X Y

private lemma zone_iff (S : Finset V) (X : Network V C D) (v : V) :
    v ∈ patchZone S X ↔ v ∈ S ∨ Touches S X.val.1 v := by
  simp only [patchZone,mem_union,mem_biUnion,mem_neighborFinset,Touches]
  exact or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl ⟨Adj.symm,Adj.symm⟩)

private lemma zone_size (S : Finset V) (X : Network V C D) :
    (patchZone S X).card ≤ (D+1)*S.card := by
  unfold patchZone
  refine (card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le |>.trans ?_)
  have h : ∑ x ∈ S, (X.val.1.neighborFinset x).card ≤ ∑ _x ∈ S, D :=
    sum_le_sum fun x _ => by rw [card_neighborFinset_eq_degree]; exact X.property.2 _
  rw [sum_const,smul_eq_mul] at h
  rw [Nat.add_mul,one_mul,Nat.mul_comm D]
  omega

private lemma locate (hc : Inside S X.val.1) (r : PatchReach S X Y) : Located S X Y := by
  induction r with
  | refl => exact ⟨hc,rfl,rfl,fun _ _ _ => Iff.rfl⟩
  | @tail Y Z _ h ih =>
    have eq : patchZone S Y = patchZone S Z := by
      ext u
      rw [zone_iff,zone_iff]
      by_cases hu : u ∈ S
      · simp [hu]
      exact or_congr Iff.rfl (h.touches u hu)
    refine ⟨h.inside,ih.zone.trans eq,ih.outside.1.trans h.color,?_⟩
    intro u hu v
    apply (ih.outside.2 _ hu v).trans
    rw [ih.zone] at hu
    have old := not_or.mp (mt (zone_iff S Y u).mpr hu)
    rw [eq] at hu
    have new := not_or.mp (mt (zone_iff S Z u).mpr hu)
    by_cases hv : v ∈ S
    · exact iff_of_false (fun e => old.2 ⟨v,hv,e⟩) (fun e => new.2 ⟨v,hv,e⟩)
    exact h.outside u old.1 v hv

/-- Lists of actual directed channels. The patch restriction is imposed
    on each edit, including the last one, and empty lists are allowed. -/
inductive PatchList (S : Finset V) :
    Network V C D → List (Move V C D) → Network V C D → Prop
  | nil (X : Network V C D) : PatchList S X [] X
  | cons {Y : Network V C D} {tail : List (Move V C D)} (e : Move V C D) (h : PatchStep S e.val.1 e.val.2)
      (rest : PatchList S e.val.2 tail Y) : PatchList S e.val.1 (e :: tail) Y

private lemma to_list (r : PatchReach S X Y) : ∃ l, PatchList S X l Y := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.nil _⟩
  | @head X W step _ ih =>
    obtain ⟨tail,h⟩ := ih
    let e : Move V C D := ⟨(X,W),step.color,step.edit⟩
    exact ⟨_,.cons e step h⟩

private lemma PatchList.chain (h : PatchList S X l Y) (q : Move V C D → ℝ)
    (hq : ∀ e, 0 < q e) : Chain (graphChannels q hq) X l Y := by
  induction h with
  | nil => exact .nil _
  | cons e _ _ ih => exact .cons e ih

private lemma PatchList.reach (h : PatchList S X l Y) : PatchReach S X Y := by
  induction h with
  | nil => exact .refl
  | cons _ step _ ih => exact .head step ih

private lemma PatchList.before (h : PatchList S X l Y) {e} (he : e ∈ l) :
    PatchReach S X e.val.1 ∧ PatchStep S e.val.1 e.val.2 := by
  induction h with
  | nil => simp at he
  | cons f step _ ih =>
    rcases List.mem_cons.mp he with rfl | hit
    · exact ⟨.refl,step⟩
    exact ⟨.head step (ih hit).1,(ih hit).2⟩

private def origins (l : List (Move V C D)) := l.map fun e => e.val.1

private lemma suffix_from (h : PatchList S X l Y) (hz : Z ∈ origins l) :
    ∃ t, PatchList S Z t Y ∧ t.length ≤ l.length := by
  induction h with
  | nil => simp [origins] at hz
  | @cons Y tail e step rest ih =>
    rw [origins,List.map_cons,List.mem_cons] at hz
    rcases hz with rfl | hit
    · exact ⟨_,.cons e step rest,le_rfl⟩
    obtain ⟨t,ht,len⟩ := ih hit
    exact ⟨t,ht,len.trans (Nat.le_succ _)⟩

private lemma distinct_origins (h : PatchList S X l Y)
    (short : ∀ t, PatchList S X t Y → l.length ≤ t.length) : (origins l).Nodup := by
  induction h with
  | nil => exact .nil
  | @cons Y tail e step rest ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro hit
      obtain ⟨t,ht,len⟩ := suffix_from rest hit
      have := short t ht
      rw [List.length_cons] at this
      omega
    · intro t ht
      exact Nat.le_of_succ_le_succ (short _ (.cons e step ht))

def patchPattern (T : Finset V) (X : Network V C D) :=
  (T ×ˢ T).filter fun a => X.val.1.Adj a.1 a.2

private lemma recover (hy : SameOutside T X Y) (hz : SameOutside T X Z)
    (code : patchPattern T Y = patchPattern T Z) : Y = Z := by
  refine Subtype.ext (Prod.ext ?_ (hy.1.symm.trans hz.1))
  ext u v
  by_cases hu : u ∈ T
  · by_cases hv : v ∈ T
    · have mem := Finset.ext_iff.mp code (u,v)
      simpa [patchPattern,hu,hv] using mem
    · exact ⟨fun a => ((hz.2 v hv u).mp ((hy.2 v hv u).mpr a.symm)).symm,
        fun a => ((hy.2 v hv u).mp ((hz.2 v hv u).mpr a.symm)).symm⟩
  exact (hy.2 u hu v).symm.trans (hz.2 u hu v)

/-- A size-independent upper bound when the patch size and degree cap
    are fixed. This deliberately counts even nonsymmetric bit tables. -/
def patchLimit (D m : ℕ) : ℕ := 2 ^ (((D+1)*m)^2)

private lemma length_bound (hc : Inside S X.val.1) (h : PatchList S X l Y)
    (nd : (origins l).Nodup) : l.length ≤ patchLimit D S.card := by
  let T := patchZone S X
  have fix (W) (hw : W ∈ (origins l).toFinset) : SameOutside T X W := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact (locate hc (h.before he).1).outside
  have bound : (origins l).toFinset.card ≤ (T ×ˢ T).powerset.card := by
    apply card_le_card_of_injOn (patchPattern T)
    · intro W _
      exact mem_powerset.mpr (filter_subset _ _)
    · intro W hw U hu e
      exact recover (fix W hw) (fix U hu) e
  rw [List.toFinset_card_of_nodup nd,origins,List.length_map,card_powerset,
    card_product,← sq] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (zone_size S X) 2))

/-- One shortest route to any admissible marker inside the patch, including
    the empty route if a marker is present. Its edits are physical channels. -/
structure MarkerRun (S : Finset V) (X : Network V C D) where
  finish : Network V C D
  center : V
  path : List (Move V C D)
  mem : center ∈ S
  mark : center ∈ markerSites finish
  legal : PatchList S X path finish
  chain : ∀ (q : Move V C D → ℝ) (hq : ∀ e, 0 < q e), Chain (graphChannels q hq) X path finish
  shortest : ∀ Z b t, b ∈ S → b ∈ markerSites Z → PatchList S X t Z → path.length ≤ t.length
  simple : (path.map fun e => e.val.1).Nodup
  bound : path.length ≤ patchLimit D S.card
  finalView : Located S X finish
  stepView : ∀ e ∈ path, Located S X e.val.1 ∧ PatchStep S e.val.1 e.val.2

/-- A shortest patch route can be chosen with no repeated source and
    length bounded solely by D and the number of patch sites. -/
theorem short_marker (hD : 3 ≤ D) (S : Finset V) (X : Network V C D)
    (hc : Inside S X.val.1) (hm : 4 ≤ S.card)
    (budget : 3*D-5 ≤ patchVacancies S X + 2 * patchRank S X.val.1) :
    Nonempty (MarkerRun S X) := by
  obtain ⟨Y,b,reach,hb,mark⟩ := patch_marker hD S X hc hm budget
  obtain ⟨l,walk⟩ := to_list reach
  have exists_length : ∃ n : ℕ, ∃ Z b t, b ∈ S ∧ b ∈ markerSites Z ∧
      PatchList S X t Z ∧ t.length = n := ⟨_,Y,b,l,hb,mark,walk,rfl⟩
  obtain ⟨Z,z,t,hz,marker,chain,eq⟩ := Nat.find_spec exists_length
  have minlen (W y r) (hy : y ∈ S) (hmark : y ∈ markerSites W) (h : PatchList S X r W) :
      t.length ≤ r.length := by
    rw [eq]
    exact Nat.find_min' exists_length ⟨W,y,r,hy,hmark,h,rfl⟩
  have nd := distinct_origins chain (fun r => minlen Z z r hz marker)
  exact ⟨Z,z,t,hz,marker,chain,chain.chain,minlen,nd,length_bound hc chain nd,
    locate hc chain.reach,fun _ he => ⟨locate hc (chain.before he).1,(chain.before he).2⟩⟩

end
end PhysicsLab.Repair
