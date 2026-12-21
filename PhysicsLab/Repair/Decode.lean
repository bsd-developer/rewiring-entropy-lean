import PhysicsLab.Repair.Rail

/-! Decode the output and the intermediate steps of
    rail_transport to control both multiplicities used in path_flux. -/

namespace PhysicsLab.Repair

open SimpleGraph
open scoped Classical

variable {V C : Type*} [Fintype V] {D L j : ℕ} {a b : V} {w : ℕ → V}
  {X Y : Network V C D}

/-- One route as furnished by rail_transport. Positive length rules out
    the case of a traveller still on the original triangle. -/
structure Journey (q : Move V C D → ℝ) (hq : ∀ e, 0 < q e) where
  start : Network V C D
  finish : Network V C D
  b : V
  a : V
  w : ℕ → V
  L : ℕ
  long : 2 ≤ L
  rail : Rail start.val.1 b a w L
  path : List (Move V C D)
  chain : Chain (graphChannels q hq) start path finish
  len : path.length = L - 1
  color : finish.val.2 = start.val.2
  finalEdges : finish.val.1.edgeSet = railEdges start.val.1 b w (L-1)
  steps : ∀ i < L - 1, ∃ e, path[i]? = some e ∧ RailStep start b w i e

private structure After (X Y : Network V C D) (b a : V) (w : ℕ → V) (L j : ℕ) : Prop where
  rail : Rail X.val.1 b a w L
  pos : 0 < j
  lt : j < L
  col : Y.val.2 = X.val.2
  edges : Y.val.1.edgeSet = railEdges X.val.1 b w j

private lemma After.rows (h : After X Y b a w L j) :
    (∀ u, Y.val.1.Adj b u ↔ u = a ∨ u = w j ∨ u = w (j+1)) ∧
    (∀ u, Y.val.1.Adj a u ↔ u = b ∨ u = w 0) ∧
    (∀ u, Y.val.1.Adj (w 0) u ↔ u = a ∨ u = w 1) := by
  have hr := h.rail
  have hab : a ≠ b := ((hr.center _).mpr (.inl rfl)).ne.symm
  obtain ⟨b0,a0⟩ := hr.skips 0 (Nat.zero_le L)
  obtain ⟨b1,a1⟩ := hr.skips 1 hr.length
  obtain ⟨bj,aj⟩ := hr.skips j h.lt.le
  obtain ⟨bn,an⟩ := hr.skips (j+1) h.lt
  have dj : w 0 ≠ w j := fun e => h.pos.ne (hr.distinct (Nat.zero_le L) h.lt.le e)
  have dn : w 0 ≠ w (j+1) := fun e =>
    Nat.zero_ne_add_one _ (hr.distinct (Nat.zero_le L) h.lt e)
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [← mem_edgeSet,h.edges]
    simp only [railEdges, railBase, Set.mem_ofPred_eq, mem_edgeSet, ne_eq, Sym2.eq_iff, hr.center]
    grind only
  · intro u
    rw [← mem_edgeSet,h.edges]
    simp only [railEdges, railBase, Set.mem_ofPred_eq, mem_edgeSet, ne_eq, Sym2.eq_iff, hr.anchor]
    grind only
  · intro u
    rw [← mem_edgeSet,h.edges]
    simp only [railEdges, railBase, Set.mem_ofPred_eq, mem_edgeSet, ne_eq, Sym2.eq_iff, hr.pendant]
    grind only

private lemma After.restore (h : After X Y b a w L j) :
    X.val.1.edgeSet = {e | e = s(b,w 0) ∨ e = s(b,w 1) ∨
      ((e = s(w j,w (j+1)) ∨ (e ∈ Y.val.1.edgeSet ∧ e ≠ s(b,w j) ∧
        e ≠ s(b,w (j+1)))) ∧ e ≠ s(w 0,w 1))} := by
  have hr := h.rail
  have h₀ : s(b,w 0) ∈ X.val.1.edgeSet := (hr.center _).mpr (.inr (.inl rfl))
  have h₁ : s(b,w 1) ∈ X.val.1.edgeSet := (hr.center _).mpr (.inr (.inr rfl))
  have no : s(w 0,w 1) ∉ X.val.1.edgeSet := by
    rw [mem_edgeSet,hr.pendant]
    exact not_or.mpr ⟨(hr.skips 1 hr.length).1.symm,(hr.skips 1 hr.length).2.symm⟩
  have link : s(w j,w (j+1)) ∈ X.val.1.edgeSet := hr.links j h.pos h.lt
  have free (i : ℕ) (hi : i ≤ L) (he : s(b,w i) ∈ X.val.1.edgeSet) :
      s(b,w i) = s(b,w 0) ∨ s(b,w i) = s(b,w 1) := by
    rcases (hr.center (w i)).mp he with e | e | e
    · exact ((hr.skips i hi).2 e.symm).elim
    · left; rw [e]
    · right; rw [e]
  have fj := free j h.lt.le
  have fn := free (j+1) h.lt
  rw [h.edges]
  ext e
  simp only [Set.mem_ofPred_eq,railEdges,railBase]
  grind only

private lemma decode {X' : Network V C D} {w' : ℕ → V} {L' j' : ℕ}
    (h : After X Y b a w L j) (h' : After X' Y b a w' L' j')
    (fwd : w (j+1) = w' (j'+1)) : X = X' := by
  obtain ⟨c,d,p⟩ := h.rows
  obtain ⟨c',d',p'⟩ := h'.rows
  have eq0 : w 0 = w' 0 :=
    ((d' _).mp ((d _).mpr (.inr rfl))).resolve_left (h.rail.skips 0 (Nat.zero_le L)).1.symm
  have next := (p (w 1)).mpr (.inr rfl)
  rw [eq0] at next
  have eq1 := ((p' _).mp next).resolve_left (h.rail.skips 1 h.rail.length).2.symm
  have back := ((c' _).mp ((c (w j)).mpr (.inr (.inl rfl)))).resolve_left
    (h.rail.skips j h.lt.le).2.symm
  have eqj := back.resolve_right fun bad => Nat.ne_of_lt (Nat.lt_succ_self j)
    (h.rail.distinct h.lt.le h.lt (bad.trans fwd.symm))
  refine Subtype.ext (Prod.ext (edgeSet_injective ?_) (h.col.symm.trans h'.col))
  rw [h.restore,h'.restore,eq0,eq1,eqj,fwd]

private noncomputable def codes (Y : Network V C D) (S : Finset V) :
    Finset (V × V × V) :=
  S.biUnion fun b =>
    let N := Y.val.1.neighborFinset b
    if N.card = 3 then N.biUnion fun a => (N.erase a).image (fun v => (b,a,v))
    else ∅

private lemma code_size (Y : Network V C D) (S : Finset V) :
    (codes Y S).card ≤ S.card * 6 := by
  apply Finset.card_biUnion_le_card_mul
  intro b _
  dsimp only
  split
  · rename_i hn
    refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans (by rw [hn])
    intro a ha
    exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem ha,hn])
  · simp

private lemma After.code (h : After X Y b a w L j) {S : Finset V} (hb : b ∈ S) :
    (b,a,w (j+1)) ∈ codes Y S := by
  have eq : Y.val.1.neighborFinset b = {a,w j,w (j+1)} := by
    ext u
    simp only [mem_neighborFinset,h.rows.1,Finset.mem_insert,Finset.mem_singleton]
  have d : w j ≠ w (j+1) :=
    fun he => Nat.ne_of_lt (Nat.lt_succ_self j) (h.rail.distinct h.lt.le h.lt he)
  have aj := (h.rail.skips j h.lt.le).2
  have an := (h.rail.skips (j+1) h.lt).2
  refine Finset.mem_biUnion.mpr ⟨b,hb,?_⟩
  dsimp only
  rw [eq, ite_eq_left (by simp [aj,an,d])]
  exact Finset.mem_biUnion.mpr ⟨a,by simp,
    Finset.mem_image.mpr ⟨w (j+1), by simp [an.symm],rfl⟩⟩

variable {q : Move V C D → ℝ} {hq : ∀ e, 0 < q e}

private lemma terminal (t : Journey q hq) :
    After t.start t.finish t.b t.a t.w t.L (t.L - 1) := by
  have hl := t.long
  exact ⟨t.rail, by omega, by omega, t.color, t.finalEdges⟩

private lemma visited (t : Journey q hq) {i : ℕ} {e : Move V C D}
    (hit : t.path[i]? = some e) :
    After t.start e.val.2 t.b t.a t.w t.L (i+1) ∧
    Exchange e.val.1.val.1 e.val.2.val.1 (t.w i) t.b (t.w (i+1)) (t.w (i+2)) := by
  have hi : i < t.L - 1 := by
    rw [← t.len]
    exact List.getElem?_eq_some_iff.mp hit |>.choose
  obtain ⟨d,hd,step⟩ := t.steps i hi
  have ed := Option.some.inj (hd.symm.trans hit)
  subst d
  exact ⟨⟨t.rail, by omega, by omega, e.property.1.symm.trans step.1,step.2.2.2⟩,step.2.2.1⟩

private lemma touched (e : Move V C D) :
    ∃ B : Finset V, B.card ≤ 4 ∧
      ∀ (t : Journey q hq) (i : ℕ), t.path[i]? = some e → t.b ∈ B := by
  by_cases h : ∃ x y z v, Exchange e.val.1.val.1 e.val.2.val.1 x y z v
  · obtain ⟨x,y,z,v,sw⟩ := h
    refine ⟨{x,y,z,v},?_,?_⟩
    · apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (Finset.card_insert_le _ _).trans
      simp
    intro t i hit
    have ex := (visited t hit).2
    have nd := ex.1
    simp at nd
    have old : s(t.w i,t.b) ∈ e.val.1.val.1.edgeSet := by rw [ex.2.2.2.2]; simp
    have gone : s(t.w i,t.b) ∉ e.val.2.val.1.edgeSet := by
      rw [ex.2.2.2.1]
      simp
      grind only
    have code : s(t.w i,t.b) ∈ ({s(x,y),s(v,z)} : Set (Sym2 V)) := by
      by_contra miss
      apply gone
      rw [sw.2.2.2.1]
      exact Or.inl ⟨old,miss⟩
    simp at code ⊢
    grind only
  · refine ⟨∅,by simp,?_⟩
    intro t i hit
    exact (h ⟨_,_,_,_,(visited t hit).2⟩).elim

private noncomputable def near (G : SimpleGraph V) (r : ℕ) (x : V) :=
  Finset.univ.filter fun y => ∃ p : G.Walk x y, p.length ≤ r

private lemma near_bound (cap : ∀ v, G.degree v ≤ D) (r : ℕ) (x : V) :
    (near G r x).card ≤ (D + 1)^r := by
  induction r generalizing x with
  | zero =>
    rw [pow_zero]
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hz).2
    exact (p.eq_of_length_eq_zero (by omega)).symm.trans (s.eq_of_length_eq_zero (by omega))
  | succ r ih =>
    have sub : near G (r+1) x ⊆ insert x ((G.neighborFinset x).biUnion (near G r)) := by
      intro y hy
      obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hy).2
      cases p with
      | nil => simp
      | @cons _ z _ adj tail =>
        rw [Walk.length_cons] at hp
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨z,(G.mem_neighborFinset _ _).mpr adj,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,tail,by omega⟩⟩)
    have hb := Finset.card_biUnion_le_card_mul (G.neighborFinset x)
      (near G r) ((D+1)^r) (fun v _ => ih v)
    rw [card_neighborFinset_eq_degree] at hb
    rw [pow_succ', Nat.add_mul, one_mul]
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ (cap _))) (Nat.pow_pos (by omega))))

private lemma After.suffix (h : After X Y b a w L j) {K : ℕ} (hk : L ≤ K) :
    w L ∈ near Y.val.1 K b := by
  have hj := h.lt
  have hi := h.pos
  have reach (m i : ℕ) (hji : j < i) (hm : i+m = L) :
      ∃ p : Y.val.1.Walk (w i) (w L), p.length ≤ m := by
    induction m generalizing i with
    | zero => rw [Nat.add_zero] at hm; exact ⟨.copy .nil rfl (congrArg w hm),by simp⟩
    | succ m ih =>
      obtain ⟨p,hp⟩ := ih (i+1) (by omega) (by omega)
      have ib := (h.rail.skips i (by omega)).1
      have nb := (h.rail.skips (i+1) (by omega)).1
      have dif : w i ≠ w j := fun he => hji.ne (h.rail.distinct hj.le (Set.mem_Iic.mpr (by omega)) he.symm)
      have dif' : w (i+1) ≠ w j :=
        fun he => (show j < i+1 by omega).ne (h.rail.distinct hj.le (Set.mem_Iic.mpr (by omega)) he.symm)
      have link : Y.val.1.Adj (w i) (w (i+1)) := by
        rw [← mem_edgeSet,h.edges]
        refine Or.inr (Or.inr ⟨Or.inr ⟨h.rail.links i (by omega) (by omega),?_,?_⟩,?_⟩)
          <;> simp [ib.symm,nb.symm,dif,dif']
      exact ⟨.cons link p,by rw [Walk.length_cons]; omega⟩
  obtain ⟨p,hp⟩ := reach (L-(j+1)) (j+1) (by omega) (by omega)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    .cons ((h.rows.1 _).mpr (.inr (.inr rfl))) p,by rw [Walk.length_cons]; omega⟩

private lemma occurrences (p : List (Move V C D)) (e : Move V C D)
    (K : ℕ) (hk : p.length ≤ K) :
    p.count e = ((Finset.range K).filter fun j => p[j]? = some e).card := by
  induction p generalizing K with
  | nil => simp
  | cons a p ih =>
    cases K with
    | zero => simp at hk
    | succ K =>
      rw [List.count_cons,ih K (by simpa using hk), Finset.card_filter,
        Finset.card_filter, Finset.sum_range_succ']
      simp only [beq_iff_eq,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq]

/-- F3 decoding. The input and ordered endpoints determine at most one
    route index. The same transition at different steps counts repeatedly.
    Only the intermediate bound depends on K. -/
theorem rail_multiplicities {ι : Type*} (I : Finset ι) (t : ι → Journey q hq)
    (K : ℕ) (short : ∀ i ∈ I, (t i).L ≤ K)
    (chosen : ∀ i ∈ I, ∀ k ∈ I, (t i).start = (t k).start →
      (t i).b = (t k).b → (t i).w (t i).L = (t k).w (t k).L → i = k) :
    (∀ Y, (I.filter fun i => (t i).finish = Y).card ≤ Fintype.card V * 6) ∧
    (∀ e, ∑ i ∈ I, (t i).path.count e ≤ 24 * ((D+1)^K * K)) := by
  constructor
  · intro Y
    let key := fun i => ((t i).b,(t i).a,(t i).w (t i).L)
    have ht (i) (hi : (t i).finish = Y) :=
      show After (t i).start Y (t i).b (t i).a (t i).w (t i).L ((t i).L-1) from
        hi ▸ terminal (t i)
    rw [← Finset.card_univ]
    apply le_trans _ (code_size Y Finset.univ)
    apply Finset.card_le_card_of_injOn key
    · intro i hi
      have hc := (ht i (Finset.mem_filter.mp hi).2).code (Finset.mem_univ _)
      rw [Nat.sub_add_cancel (t i).rail.length] at hc
      exact hc
    · intro i hi k hk eq
      obtain ⟨ii,fi⟩ := Finset.mem_filter.mp hi
      obtain ⟨ik,fk⟩ := Finset.mem_filter.mp hk
      simp only [key,Prod.mk.injEq] at eq
      obtain ⟨be,ae,we⟩ := eq
      refine chosen i ii k ik ?_ be we
      have h := ht i fi
      rw [be,ae] at h
      apply decode h (ht k fk)
      rw [Nat.sub_add_cancel (t i).rail.length,Nat.sub_add_cancel (t k).rail.length,we]
  · intro e
    obtain ⟨B,size,hB⟩ := touched (q := q) (hq := hq) e
    let P := (I ×ˢ Finset.range K).filter fun p => (t p.1).path[p.2]? = some e
    have count : (∑ i ∈ I, (t i).path.count e) = P.card := by
      unfold P
      rw [Finset.card_filter,Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i hi
      rw [occurrences _ _ K ((t i).len.le.trans ((Nat.sub_le _ _).trans (short i hi))),
        Finset.card_filter]
    rw [count]
    let key := fun p : ι × ℕ =>
      let r := t p.1
      ((r.b,r.a,r.w (p.2+2)), r.w r.L, p.2)
    let options := fun u : V × V × V =>
      (near e.val.2.val.1 K u.1 ×ˢ Finset.range K).image fun x => (u,x)
    let catalog := (codes e.val.2 B).biUnion options
    have cov : Set.MapsTo key (↑P : Set (ι × ℕ)) ↑catalog := by
      rintro ⟨i,j⟩ hp
      have hi := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
      have hit : (t i).path[j]? = some e := (Finset.mem_filter.mp hp).2
      have hv := (visited (t i) hit).1
      exact Finset.mem_biUnion.mpr ⟨_,hv.code (hB _ _ hit), Finset.mem_image.mpr
        ⟨((t i).w (t i).L,j), Finset.mem_product.mpr
          ⟨hv.suffix (short i hi.1),hi.2⟩,rfl⟩⟩
    have inj : Set.InjOn key (↑P : Set (ι × ℕ)) := by
      rintro ⟨i,j⟩ hip ⟨k,r⟩ hkp eq
      have hi := (Finset.mem_product.mp (Finset.mem_filter.mp hip).1).1
      have hk := (Finset.mem_product.mp (Finset.mem_filter.mp hkp).1).1
      have vi := (visited (t i) (i := j) (e := e) (Finset.mem_filter.mp hip).2).1
      have vk := (visited (t k) (i := r) (e := e) (Finset.mem_filter.mp hkp).2).1
      simp only [key,Prod.mk.injEq] at eq
      obtain ⟨⟨be,ae,we⟩,dest,jr⟩ := eq
      refine Prod.ext (chosen i hi k hk ?_ be dest) jr
      rw [be,ae] at vi
      exact decode vi vk we
    apply (Finset.card_le_card_of_injOn key cov inj).trans
    apply le_trans _ (Nat.mul_le_mul_right ((D+1)^K * K)
      ((code_size e.val.2 B).trans (Nat.mul_le_mul_right 6 size)))
    apply Finset.card_biUnion_le_card_mul
    intro u _
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right K (near_bound e.val.2.property.2 K u.1)

end PhysicsLab.Repair
