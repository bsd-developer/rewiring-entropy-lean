import PhysicsLab.Repair.ShortMarker

/-! Count collisions using a common labelled ball in the
    observed state, allowing different patches for every input and root. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} [Fintype V] {D m : ℕ} {S : Finset V} {X Y : Network V C D}

/-- A root qualifies once, regardless of the number of possible patches. -/
def eligibleRoots (X : Network V C D) (m : ℕ) : Finset V :=
  univ.filter fun u => ∃ S : Finset V, u ∈ S ∧ S.card ≤ m ∧ Inside S X.val.1 ∧
    4 ≤ S.card ∧ 3*D-5 ≤ patchVacancies S X + 2 * patchRank S X.val.1

abbrev RootIndex (V C : Type*) [Fintype V] (D m : ℕ) :=
  Σ X : Network V C D, ↥(eligibleRoots X m)

/-- One actual witness patch and its chosen route, indexed by input and root. -/
structure RootRun (i : RootIndex V C D m) where
  patch : Finset V
  root : i.2.val ∈ patch
  size : patch.card ≤ m
  connected : Inside patch i.1.val.1
  lower : 4 ≤ patch.card
  budget : 3*D-5 ≤ patchVacancies patch i.1 + 2 * patchRank patch i.1.val.1
  trip : MarkerRun patch i.1

private lemma choose_run (hD : 3 ≤ D) (i : RootIndex V C D m) : Nonempty (RootRun i) := by
  obtain ⟨S,root,size,hc,hm,budget⟩ := (mem_filter.mp i.2.property).2
  obtain ⟨t⟩ := short_marker hD S i.1 hc hm budget
  exact ⟨S,root,size,hc,hm,budget,t⟩

/-- One table of ordered adjacency bits and one root, in a single ball. -/
def patchLoad (D m : ℕ) : ℕ :=
  let B := (D+1)^(m+2)
  B * 2^(B^2)

private def around (X : Network V C D) (z : V) : ℕ → Finset V
  | 0 => {z}
  | n+1 => patchZone (around X z n) X

private lemma around_bound (X : Network V C D) (z : V) (n : ℕ) :
    (around X z n).card ≤ (D+1)^n := by
  induction n with
  | zero => simp [around]
  | succ n ih =>
    let T := around X z n
    have bound := card_biUnion_le_card_mul T (fun x => X.val.1.neighborFinset x) D
      (fun x _ => by rw [card_neighborFinset_eq_degree]; exact X.property.2 _)
    rw [around,patchZone,pow_succ,Nat.mul_add,Nat.mul_one]
    exact (card_union_le _ _).trans ((Nat.add_le_add ih
      (bound.trans (Nat.mul_le_mul_right D ih))).trans (Nat.add_comm _ _).le)

private lemma around_mem {x z : V} {n : ℕ} (h : X.val.1.dist x z ≤ n) :
    x ∈ around X z n := by
  induction n generalizing x with
  | zero =>
    have e := X.property.1.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa [around] using e
  | succ n ih =>
    obtain ⟨w,len⟩ := X.property.1.exists_walk_length_eq_dist x z
    rw [← len] at h
    cases w with
    | nil =>
      rw [around,patchZone]
      exact mem_union_left _ (ih (by simp))
    | @cons u v _ e w =>
      rw [Walk.length_cons] at h
      rw [around,patchZone]
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,ih ((dist_le w).trans (by omega)),
        (mem_neighborFinset _ _ _).mpr e.symm⟩)

private lemma near_patch {y} (hy : y ∈ patchZone S Y) :
    ∃ a ∈ S, Y.val.1.dist y a ≤ 1 := by
  rcases mem_union.mp hy with hit | hit
  · exact ⟨y,hit,by simp⟩
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hit
  exact ⟨a,ha,(dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp h).symm).le⟩

private lemma enclose (hc : Inside S Y.val.1) (hm : S.card ≤ m) {z : V}
    (hz : z ∈ patchZone S Y) : patchZone S Y ⊆ around Y z (m+2) := by
  intro y hy
  obtain ⟨a,ha,da⟩ := near_patch hy
  obtain ⟨b,hb,db⟩ := near_patch hz
  have conn : (Y.val.1.induce (S : Set V)).Connected := hc
  obtain ⟨p,hp,_⟩ := conn.exists_path_of_dist ⟨a,ha⟩ ⟨b,hb⟩
  have len : p.length < S.card := hp.length_lt.trans_eq (Fintype.card_coe S)
  have d : Y.val.1.dist a b ≤ p.length := by
    have l := dist_le (p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom)
    rw [Walk.length_map] at l
    exact l
  have := Y.property.1.dist_triangle (u := y) (v := a) (w := b)
  have := Y.property.1.dist_triangle (u := y) (v := b) (w := z)
  rw [dist_comm] at db
  exact around_mem (by omega)

private lemma changed (e : Move V C D) :
    ∃ u v, ¬(e.val.1.val.1.Adj u v ↔ e.val.2.val.1.Adj u v) := by
  let G := e.val.1.val.1
  let F := e.val.2.val.1
  have dropped {A B : Set (Sym2 V)} {u v} (c : Change G F A B)
      (mem : s(u,v) ∈ A) (out : s(u,v) ∉ B) : ¬(G.Adj u v ↔ F.Adj u v) := by
    have old : s(u,v) ∈ G.edgeSet := by rw [c.2]; exact .inr mem
    have gone : s(u,v) ∉ F.edgeSet := by
      rw [c.1]
      exact fun h => h.elim (fun h => h.2 mem) out
    exact fun eq => gone (eq.mp old)
  rcases e.property.2 with ⟨x,b,r,t,nd,_,_,c⟩ | ⟨x,b,r,nd,_,_,c⟩ |
    ⟨x,b,r,_,_,_,_,_,c⟩
  · refine ⟨x,b,dropped c (by simp) ?_⟩
    simp at nd
    simp [nd]
  · refine ⟨x,b,dropped c (by simp) ?_⟩
    simp at nd
    simp [nd]
  · rcases c with add | del
    · have old : s(x,r) ∉ G.edgeSet := by rw [add.2]; simp
      have new : s(x,r) ∈ F.edgeSet := by rw [add.1]; simp
      exact ⟨x,r,fun eq => old (eq.mpr new)⟩
    · exact ⟨x,r,dropped del (by simp) (by simp)⟩

private lemma change_near {u v} (h : PatchStep S X Y)
    (diff : ¬(X.val.1.Adj u v ↔ Y.val.1.Adj u v)) : u ∈ patchZone S X := by
  by_cases hu : u ∈ S
  · exact mem_union_left _ hu
  have hv : v ∈ S := by
    by_contra out
    exact diff (h.outside _ hu _ out)
  have hit : Touches S X.val.1 u := by
    by_contra no
    exact diff (iff_of_false (fun e => no ⟨v,hv,e⟩)
      (fun e => no ((h.touches _ hu).mpr ⟨v,hv,e⟩)))
  obtain ⟨w,hw,edge⟩ := hit
  exact mem_union_right _ (mem_biUnion.mpr ⟨w,hw,(mem_neighborFinset _ _ _).mpr edge.symm⟩)

private lemma recover_initial {A B : Network V C D} {T : Finset V}
    (ha : SameOutside T A Y) (hb : SameOutside T B Y)
    (eq : patchPattern T A = patchPattern T B) : A = B := by
  refine Subtype.ext (Prod.ext ?_ (ha.1.trans hb.1.symm))
  have row (v) (hv : v ∉ T) (u) := (ha.2 v hv u).trans (hb.2 v hv u).symm
  ext u v
  by_cases hu : u ∈ T
  · by_cases hv : v ∈ T
    · have e := Finset.ext_iff.mp eq (u,v)
      simpa [patchPattern,hu,hv] using e
    · exact ⟨fun a => ((row _ hv _).mp a.symm).symm,
        fun a => ((row _ hv _).mpr a.symm).symm⟩
  exact row _ hu _

private lemma index_eq {i j : RootIndex V C D m} (h : i.1 = j.1)
    (e : i.2.val = j.2.val) : i = j := by
  obtain ⟨A,a⟩ := i
  obtain ⟨B,b⟩ := j
  change A = B at h
  subst B
  have := Subtype.ext (show a.val = b.val from e)
  exact congrArg (Sigma.mk A) this

private lemma collision (t : ∀ i : RootIndex V C D m, RootRun i)
    (I : Finset (RootIndex V C D m)) (Y : Network V C D) (z : V)
    (obs : ∀ i ∈ I, Located (t i).patch i.1 Y ∧ z ∈ patchZone (t i).patch Y) :
    I.card ≤ patchLoad D m := by
  let T := around Y z (m+2)
  have encl (i) (hi : i ∈ I) : patchZone (t i).patch i.1 ⊆ T := by
    obtain ⟨v,hz⟩ := obs i hi
    rw [v.zone]
    exact enclose v.inside (t i).size hz
  have away (i) (hi : i ∈ I) : SameOutside T i.1 Y := by
    have off := (obs i hi).1.outside
    exact ⟨off.1,fun u hu => off.2 u fun hit => hu (encl i hi hit)⟩
  have bound : I.card ≤ (T ×ˢ (T ×ˢ T).powerset).card := by
    apply card_le_card_of_injOn (fun i => (i.2.val,patchPattern T i.1))
    · intro i hi
      exact mem_product.mpr ⟨encl i hi (mem_union_left _ (t i).root),
        mem_powerset.mpr (filter_subset _ _)⟩
    · intro i hi j hj e
      obtain ⟨r,code⟩ := Prod.mk.inj e
      exact index_eq (recover_initial (away i hi) (away j hj) code) r
  rw [card_product,card_powerset,card_product,← sq] at bound
  have cap := around_bound Y z (m+2)
  exact bound.trans (Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left cap 2)))

variable [Fintype C]

private lemma finish_count (t : ∀ i : RootIndex V C D m, RootRun i) (Y : Network V C D) :
    (univ.filter fun i => (t i).trip.finish = Y).card ≤
      (markerSites Y).card * patchLoad D m := by
  let I := univ.filter fun i => (t i).trip.finish = Y
  let center := fun i => (t i).trip.center
  have marked : Set.MapsTo center (I : Set _) (markerSites Y : Set V) := by
    intro i hi
    change (t i).trip.center ∈ markerSites Y
    rw [← (mem_filter.mp hi).2]
    exact (t i).trip.mark
  rw [card_eq_sum_card_fiberwise marked]
  calc
    _ ≤ ∑ _z ∈ markerSites Y, patchLoad D m := by
      refine sum_le_sum ?_
      intro z _
      refine collision t _ Y z ?_
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rw [← (mem_filter.mp hi).2,← he]
      exact ⟨(t i).trip.finalView,mem_union_left _ (t i).trip.mem⟩
    _ = _ := by simp

private lemma use_count (t : ∀ i : RootIndex V C D m, RootRun i) (e : Move V C D) :
    ∑ i, (t i).trip.path.count e ≤ patchLoad D m := by
  obtain ⟨z,w,diff⟩ := changed e
  have eq (i) : (t i).trip.path.count e = if e ∈ (t i).trip.path then 1 else 0 :=
    (List.Nodup.of_map (fun f : Move V C D => f.val.1) (t i).trip.simple).count
  simp_rw [eq]
  rw [← card_filter]
  refine collision t _ e.val.1 z ?_
  intro i hi
  obtain ⟨view,step⟩ := (t i).trip.stepView e (mem_filter.mp hi).2
  exact ⟨view,change_near step diff⟩

/-- Choose one patch and one run per qualifying input and root. Count
    empty routes at their outputs and every occurrence of each directed
    state pair in the original full channel set. -/
theorem patch_multiplicities (V C : Type*) [Fintype V] [Fintype C] (D m : ℕ) (hD : 3 ≤ D) :
    ∃ t : ∀ i : RootIndex V C D m, RootRun i,
      (∀ i, (t i).trip.path.length ≤ patchLimit D m) ∧
      (∀ Y, (univ.filter fun i => (t i).trip.finish = Y).card ≤
        (markerSites Y).card * patchLoad D m) ∧
      ∀ e, ∑ i, (t i).trip.path.count e ≤ patchLoad D m := by
  let t := fun i : RootIndex V C D m => Classical.choice (choose_run hD i)
  refine ⟨t,fun i => (t i).trip.bound.trans ?_,finish_count t,use_count t⟩
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (t i).size) _)

end
end PhysicsLab.Repair
