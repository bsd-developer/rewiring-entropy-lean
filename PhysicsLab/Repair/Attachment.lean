import PhysicsLab.Repair.PatchMinimum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Advance a contact along an internal edge without
    losing a protected path. A full receiver trades a spare edge back. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} {G F : SimpleGraph V} {x b r t : V} {D : ℕ} {S : Finset V}

/-- Only x moves when t=x. Otherwise t is the returning attachment. -/
private structure Plan (G : SimpleGraph V) (x b r t : V) : Prop where
  br : G.Adj b r
  bx : G.Adj b x
  xr : x ≠ r
  free : ¬ G.Adj r x
  tb : t ≠ b
  tr : t ≠ r
  back : t ≠ x → G.Adj r t ∧ ¬G.Adj b t

private def flip (x t b r u : V) : Equiv.Perm V :=
  if u = x ∨ u = t then Equiv.swap b r else Equiv.refl V

private structure Rows (G F : SimpleGraph V) (x b r t : V) : Prop where
  left : ∀ v, F.Adj b v ↔ (G.Adj b v ∧ v ≠ x) ∨ (t ≠ x ∧ v = t)
  right : ∀ v, F.Adj r v ↔ (G.Adj r v ∧ v ≠ t) ∨ v = x
  other : ∀ u, u ≠ b → u ≠ r → ∀ v, F.Adj u v ↔ G.Adj u (flip x t b r u v)

private lemma realize (p : Plan G x b r t) : ∃ F, Rows G F x b r t := by
  let F : SimpleGraph V := {
    Adj u v := G.Adj (flip x t b r v u) (flip x t b r u v)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
  have fb : flip x t b r b = Equiv.refl V := by simp [flip,p.bx.ne,p.tb.symm]
  have fr : flip x t b r r = Equiv.refl V := by simp [flip,p.xr.symm,p.tr.symm]
  refine ⟨F,?_,?_,?_⟩
  · intro v
    change G.Adj (flip x t b r v b) (flip x t b r b v) ↔ _
    rw [fb,Equiv.refl_apply,flip]
    split
    · rw [Equiv.swap_apply_left]
      have f := p.free
      have k := p.back
      grind only
    · rw [Equiv.refl_apply]
      grind only
  · intro v
    change G.Adj (flip x t b r v r) (flip x t b r r v) ↔ _
    rw [fr,Equiv.refl_apply,flip]
    split
    · rw [Equiv.swap_apply_right]
      have f := p.bx
      have k := p.back
      grind only
    · rw [Equiv.refl_apply]
      grind only
  · intro u ub ur v
    change G.Adj (flip x t b r v u) _ ↔ _
    have e : flip x t b r v u = u := by
      unfold flip
      split
      · exact Equiv.swap_apply_of_ne_of_ne ub ur
      · rfl
    rw [e]

private lemma Rows.side (h : Rows G F x b r t) (u v : V) (ub : u ≠ b) (ur : u ≠ r)
    (vb : v ≠ b) (vr : v ≠ r) : F.Adj u v ↔ G.Adj u v := by
  rw [h.other _ ub ur,flip]
  split
  · rw [Equiv.swap_apply_of_ne_of_ne vb vr]
  · rfl

private lemma Rows.center (h : Rows G F x b r t) (p : Plan G x b r t) : F.Adj b r :=
  (h.left _).mpr (.inl ⟨p.br,p.xr.symm⟩)

private lemma Rows.cover (h : Rows G F x b r t) (p : Plan G x b r t) {u v : V}
    (edge : G.Adj u v) :
    F.Adj u v ∨ (F.Adj u b ∧ F.Adj b v) ∨ (F.Adj u r ∧ F.Adj r v) := by
  have l (y) (a : G.Adj b y) : F.Adj b y ∨ F.Adj r y := by
    by_cases e : y = x
    · exact .inr ((h.right _).mpr (.inr e))
    · exact .inl ((h.left _).mpr (.inl ⟨a,e⟩))
  have d (y) (a : G.Adj r y) : F.Adj r y ∨ F.Adj b y := by
    by_cases e : y = t
    · have ne : t ≠ x := fun eq => p.free ((e.trans eq) ▸ a)
      exact .inr ((h.left _).mpr (.inr ⟨ne,e⟩))
    · exact .inl ((h.right _).mpr (.inl ⟨a,e⟩))
  have br := h.center p
  by_cases ub : u = b
  · subst u
    exact (l _ edge).imp_right fun a => .inr ⟨br,a⟩
  by_cases ur : u = r
  · subst u
    exact (d _ edge).imp_right fun a => .inl ⟨br.symm,a⟩
  by_cases vb : v = b
  · subst v
    exact (l _ edge.symm).imp Adj.symm fun a => .inr ⟨a.symm,br.symm⟩
  by_cases vr : v = r
  · subst v
    exact (d _ edge.symm).imp Adj.symm fun a => .inl ⟨a.symm,br⟩
  exact .inl ((h.side u v ub ur vb vr).mpr edge)

private lemma connected_via (conn : G.Connected) (b r : V)
    (cover : ∀ {u v}, G.Adj u v →
      F.Adj u v ∨ (F.Adj u b ∧ F.Adj b v) ∨ (F.Adj u r ∧ F.Adj r v)) :
    F.Connected := by
  have := conn.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := conn u v
  induction p with
  | nil => exact .refl _
  | cons h _ ih =>
    rcases cover h with a | ⟨a,d⟩ | ⟨a,d⟩
    · exact a.reachable.trans ih
    · exact a.reachable.trans (d.reachable.trans ih)
    · exact a.reachable.trans (d.reachable.trans ih)

private lemma Rows.changes (h : Rows G F x b r t) (p : Plan G x b r t) (e : Sym2 V) :
    e ∈ F.edgeSet ↔ (e ∈ G.edgeSet ∧ e ≠ s(x,b) ∧ (t = x ∨ e ≠ s(t,r))) ∨
      e = s(x,r) ∨ (t ≠ x ∧ e = s(t,b)) := by
  have nr := p.br.ne
  have xb := p.bx.ne.symm
  have xr := p.xr
  have tb := p.tb
  have tr := p.tr
  let goal := fun e : Sym2 V => e ∈ F.edgeSet ↔
    (e ∈ G.edgeSet ∧ e ≠ s(x,b) ∧ (t = x ∨ e ≠ s(t,r))) ∨
      e = s(x,r) ∨ (t ≠ x ∧ e = s(t,b))
  have left (v) : goal s(b,v) := by
    simp only [goal,mem_edgeSet,h.left,ne_eq,Sym2.eq_iff]
    grind only
  have right (v) : goal s(r,v) := by
    have free := p.free
    simp only [goal,mem_edgeSet,h.right,ne_eq,Sym2.eq_iff]
    grind only
  change goal e
  obtain ⟨u,v⟩ := e
  change goal s(u,v)
  by_cases ub : u = b
  · subst u; exact left _
  by_cases ur : u = r
  · subst u; exact right _
  by_cases vb : v = b
  · subst v; rw [Sym2.eq_swap]; exact left _
  by_cases vr : v = r
  · subst v; rw [Sym2.eq_swap]; exact right _
  simp only [goal,mem_edgeSet,h.side u v ub ur vb vr,ne_eq,Sym2.eq_iff]
  grind only

private lemma Rows.move (h : Rows G F x b r t) (p : Plan G x b r t) :
    (t = x → Slide G F x b r) ∧ (t ≠ x → Exchange G F x b r t) := by
  have xb : s(x,b) ∈ G.edgeSet := p.bx.symm
  have xr : s(x,r) ∉ G.edgeSet := fun a => p.free (G.mem_edgeSet.mp a).symm
  constructor
  · intro eq
    subst t
    refine ⟨by simp [p.bx.ne.symm,p.xr,p.br.ne],p.br,h.center p,?_,?_⟩ <;> ext e <;>
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff,h.changes p] <;> grind only
  · intro ne
    have tr : s(t,r) ∈ G.edgeSet := (p.back ne).1.symm
    have tb : s(t,b) ∉ G.edgeSet := fun a => (p.back ne).2 (G.mem_edgeSet.mp a).symm
    refine ⟨by simp [p.bx.ne.symm,p.xr,p.br.ne,ne.symm,p.tb.symm,p.tr.symm],
      p.br,h.center p,?_,?_⟩ <;> ext e <;>
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,
        h.changes p] <;> grind only

variable [Fintype V]

private lemma Rows.other_degree (h : Rows G F x b r t) (u : V) (ub : u ≠ b) (ur : u ≠ r) :
    F.degree u = G.degree u := by
  have eq : F.neighborFinset u = (G.neighborFinset u).image (flip x t b r u) := by
    ext v
    rw [mem_neighborFinset,h.other _ ub ur,mem_image]
    have inv (y) : flip x t b r u (flip x t b r u y) = y := by
      unfold flip
      split
      · exact Equiv.swap_apply_self _ _ _
      · rfl
    constructor
    · intro a
      exact ⟨_,(G.mem_neighborFinset _ _).mpr a,inv _⟩
    · rintro ⟨y,a,rfl⟩
      rw [inv]
      exact (G.mem_neighborFinset _ _).mp a
  rw [← card_neighborFinset_eq_degree,eq,card_image_of_injective _ (Equiv.injective _),
    card_neighborFinset_eq_degree]

private lemma Rows.degrees (h : Rows G F x b r t) (p : Plan G x b r t) :
    (t = x → F.degree b + 1 = G.degree b ∧ F.degree r = G.degree r + 1) ∧
    (t ≠ x → F.degree b = G.degree b ∧ F.degree r = G.degree r) := by
  have xb := (G.mem_neighborFinset b x).mpr p.bx
  have xr : x ∉ G.neighborFinset r := fun a => p.free ((G.mem_neighborFinset r x).mp a)
  simp only [← card_neighborFinset_eq_degree]
  constructor
  · intro eq
    subst t
    have l : F.neighborFinset b = (G.neighborFinset b).erase x := by
      ext y
      simp [h.left,and_comm]
    have d : F.neighborFinset r = insert x (G.neighborFinset r) := by
      ext y
      simp only [mem_insert,mem_neighborFinset,h.right]
      tauto
    rw [l,d,card_erase_add_one xb,card_insert_of_notMem xr]
    simp
  · intro ne
    have tr := (G.mem_neighborFinset r t).mpr (p.back ne).1
    have tb : t ∉ G.neighborFinset b := fun a => (p.back ne).2 ((G.mem_neighborFinset b t).mp a)
    have l : F.neighborFinset b = insert t ((G.neighborFinset b).erase x) := by
      ext y
      simp only [mem_insert,mem_erase,mem_neighborFinset,h.left]
      tauto
    have d : F.neighborFinset r = insert x ((G.neighborFinset r).erase t) := by
      ext y
      simp only [mem_insert,mem_erase,mem_neighborFinset,h.right]
      tauto
    rw [l,d,card_insert_of_notMem (fun ha => tb (mem_of_mem_erase ha)),
      card_insert_of_notMem (fun ha => xr (mem_of_mem_erase ha)),card_erase_add_one xb,
      card_erase_add_one tr]
    simp

private lemma Rows.total (h : Rows G F x b r t) (p : Plan G x b r t) :
    F.edgeFinset.card = G.edgeFinset.card := by
  let A : Finset V := (univ.erase b).erase r
  have rest : (∑ v ∈ A, F.degree v) = ∑ v ∈ A, G.degree v := by
    refine sum_congr rfl ?_
    intro v hv
    obtain ⟨vr,hv⟩ := mem_erase.mp hv
    exact h.other_degree v (mem_erase.mp hv).1 vr
  have count (J : SimpleGraph V) :
      J.degree b + (J.degree r + ∑ v ∈ A, J.degree v) = 2 * J.edgeFinset.card := by
    rw [← J.sum_degrees_eq_twice_card_edges]
    unfold A
    rw [add_sum_erase _ (fun v => J.degree v) (show r ∈ univ.erase b from
      mem_erase.mpr ⟨p.br.ne.symm,mem_univ _⟩),add_sum_erase _ (fun v => J.degree v) (mem_univ b)]
  have f := count F
  have g := count G
  rw [rest] at f
  rcases eq_or_ne t x with e | e
  · obtain ⟨l,d⟩ := (h.degrees p).1 e
    omega
  · obtain ⟨l,d⟩ := (h.degrees p).2 e
    omega

omit [Fintype V] in
private lemma Rows.outside_touches (h : Rows G F x b r t) (p : Plan G x b r t)
    (hb : b ∈ S) (hr : r ∈ S) (u : V) (hu : u ∉ S) :
    Touches S G u ↔ Touches S F u := by
  constructor
  · rintro ⟨v,hv,a⟩
    rcases h.cover p a with f | ⟨f,_⟩ | ⟨f,_⟩
    · exact ⟨v,hv,f⟩
    · exact ⟨b,hb,f⟩
    · exact ⟨r,hr,f⟩
  · rintro ⟨v,hv,a⟩
    have ub : u ≠ b := fun e => hu (e.symm ▸ hb)
    have ur : u ≠ r := fun e => hu (e.symm ▸ hr)
    refine ⟨_,?_,(h.other _ ub ur v).mp a⟩
    unfold flip
    split
    · rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    · exact hv

private lemma Rows.cap (h : Rows G F x b r t) (p : Plan G x b r t)
    (bound : ∀ v, G.degree v ≤ D) (vac : t = x ↔ G.degree r < D) :
    ∀ v, F.degree v ≤ D := by
  intro v
  have db := bound b
  have dr := bound r
  by_cases vb : v = b
  · subst v
    rcases eq_or_ne t x with e | e
    · have := (h.degrees p).1 e
      omega
    · exact ((h.degrees p).2 e).1.trans_le db
  by_cases vr : v = r
  · subst v
    rcases eq_or_ne t x with e | e
    · rw [((h.degrees p).1 e).2]
      exact vac.mp e
    · exact ((h.degrees p).2 e).2.trans_le dr
  exact (h.other_degree v vb vr).trans_le (bound v)

private lemma plan_exists (hD : 3 ≤ D) (Y : Network V C D)
    (no : NoShared S Y.val.1) (hb : b ∈ S) (hr : r ∈ S)
    (br : Y.val.1.Adj b r) (bx : Y.val.1.Adj b x) (xr : x ≠ r)
    (T : Finset V) (hT : T.card ≤ 2) (bt : b ∈ T) :
    ∃ t, Plan Y.val.1 x b r t ∧ (t = x ↔ Y.val.1.degree r < D) ∧ (t ≠ x → t ∉ T) := by
  have free := no b hb r hr br x bx
  by_cases vac : Y.val.1.degree r < D
  · exact ⟨x,⟨br,bx,xr,free,bx.ne.symm,xr,fun h => (h rfl).elim⟩,
      iff_of_true rfl vac,fun h => (h rfl).elim⟩
  have ns : ¬ Y.val.1.neighborFinset r ⊆ T := by
    intro h
    have := card_le_card h
    rw [card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨t,ht,out⟩ := Finset.not_subset.mp ns
  have rt := (Y.val.1.mem_neighborFinset r t).mp ht
  have tx : t ≠ x := fun e => free (e ▸ rt)
  exact ⟨t,⟨br,bx,xr,free,fun e => out (e.symm ▸ bt),rt.ne.symm,
    fun _ => ⟨rt,no r hr b hb br.symm t rt⟩⟩,iff_of_false tx vac,fun _ => out⟩

/-- Move x from b to r while protecting up to two contacts of r, including b.
    If r has a vacancy this is a slide. Otherwise it is an exchange. The
    returned contact can be another vertex of the path joined by a chord. -/
theorem advance_attachment (hD : 3 ≤ D) (S : Finset V) (X Y : Network V C D)
    (hc : Inside S X.val.1) (hY : PatchMin S X Y) (hb : b ∈ S) (hr : r ∈ S)
    (br : Y.val.1.Adj b r) (bx : Y.val.1.Adj b x) (xr : x ≠ r)
    (T : Finset V) (hT : T.card ≤ 2) (bt : b ∈ T) :
    ∃ Z, PatchStep S Y Z ∧ PatchMin S X Z ∧ Z.val.1.Adj r x ∧
      (∀ u v, Y.val.1.Adj u v → s(u,v) ≠ s(x,b) →
        (u = r → v ∈ T) → (v = r → u ∈ T) → Z.val.1.Adj u v) ∧
      (Y.val.1.degree r < D →
        Slide Y.val.1 Z.val.1 x b r ∧ Z.val.1.degree b + 1 = Y.val.1.degree b ∧
        Z.val.1.degree r = Y.val.1.degree r + 1 ∧
        ∀ u, u ≠ b → u ≠ r → Z.val.1.degree u = Y.val.1.degree u) ∧
      (Y.val.1.degree r = D → ∃ t ∉ T, Exchange Y.val.1 Z.val.1 x b r t) := by
  obtain ⟨inside,no⟩ := (patch_minimum S X hc).2 Y hY
  obtain ⟨t,p,vac,out⟩ := plan_exists hD Y no hb hr br bx xr T hT bt
  obtain ⟨F,h⟩ := realize p
  have conn := connected_via Y.property.1 b r (h.cover p)
  have newin : Inside S F := connected_via inside ⟨b,hb⟩ ⟨r,hr⟩ fun {_ _} a => h.cover p a
  let Z : Network V C D := ⟨(F,Y.val.2),conn,h.cap p Y.property.2 vac⟩
  have edit : Edit Y.val.1 F := by
    rcases eq_or_ne t x with e | e
    · exact .inr (.inl ⟨x,b,r,(h.move p).1 e⟩)
    · exact .inl ⟨x,b,r,t,(h.move p).2 e⟩
  have ub (u : V) (hu : u ∉ S) : u ≠ b := fun e => hu (e.symm ▸ hb)
  have ur (u : V) (hu : u ∉ S) : u ≠ r := fun e => hu (e.symm ▸ hr)
  have step : PatchStep S Y Z := ⟨rfl,edit,newin,
    fun u hu v hv => (h.side u v (ub u hu) (ur u hu) (ub v hv) (ur v hv)).symm,
    h.outside_touches p hb hr,fun u hu => (h.other_degree u (ub u hu) (ur u hu)).le⟩
  refine ⟨Z,step,⟨hY.reach.tail step,fun W hw => (h.total p).le.trans (hY.least W hw)⟩,
    (h.right _).mpr (.inr rfl),?_,?_,?_⟩
  · intro u v edge keep tu tv
    refine (h.changes p s(u,v)).mpr (.inl ⟨edge,keep,?_⟩)
    by_cases e : t = x
    · exact .inl e
    refine .inr fun he => out e ?_
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact tv rfl
    · exact tu rfl
  · intro lt
    have e := vac.mpr lt
    exact ⟨(h.move p).1 e,((h.degrees p).1 e).1,((h.degrees p).1 e).2,h.other_degree⟩
  · intro eq
    have ne : t ≠ x := fun e => (vac.mp e).ne eq
    exact ⟨t,out ne,(h.move p).2 ne⟩

end
end PhysicsLab.Repair
