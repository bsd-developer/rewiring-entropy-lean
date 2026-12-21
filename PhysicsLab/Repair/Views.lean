import PhysicsLab.Repair.Tether

/-! Compare the actual views before and after opposite
    exchanges by joining a matched endpoint map to the unchanged middle. -/

namespace PhysicsLab.Repair

open SimpleGraph

variable {V C : Type*} {G H H' : SimpleGraph V} {color : V → C}
  {R L L' j k : ℕ} {w w' : ℕ → V} {b a c d : V} {M : Set V} {f g : V → V}

/-- A map of the original coloured endpoint ball. Outside the ball
    no condition is placed on f. The numerical depth is rooted distance. -/
structure EndMap (G : SimpleGraph V) (color : V → C) (R : ℕ)
    (b a l r c d l' r' : V) (f g : V → V) : Prop where
  center : f b = c
  anchor : f a = d
  pendant : f l = l'
  mouth : f r = r'
  left : ∀ x, G.dist b x ≤ 4*R+20 → g (f x) = x
  depth : ∀ x, G.dist b x ≤ 4*R+20 → G.dist c (f x) = G.dist b x
  colors : ∀ x, G.dist b x ≤ 4*R+20 → color (f x) = color x
  adj : ∀ x y, G.dist b x ≤ 4*R+20 → G.dist b y ≤ 4*R+20 →
    (G.Adj x y ↔ G.Adj (f x) (f y))

/-- Only the coloured induced neighbourhoods in the two current states
    are compared. The correspondence of the marked endpoints is separate. -/
structure ViewMap (H H' : SimpleGraph V) (col col' : V → C)
    (S S' : Set V) (R : ℕ) (p : V → V) : Prop where
  bij : Set.BijOn p (seen H S R) (seen H' S' R)
  colors : ∀ u ∈ seen H S R, col' (p u) = col u
  adj : ∀ u ∈ seen H S R, ∀ v ∈ seen H S R, (H.Adj u v ↔ H'.Adj (p u) (p v))

private def Safe (G : SimpleGraph V) (b c : V) (R : ℕ) (x : V) :=
  G.dist b x ≤ R+1 ∨ farFrom G b c (R+3) x

private noncomputable def patch (G : SimpleGraph V) (b : V) (R : ℕ) (f : V → V) (x : V) :=
  if G.dist b x ≤ R+1 then f x else x

private lemma safe_seen (conn : G.Connected) (h : Rail G b a w L)
    (hj : j < L) (he : H.edgeSet = railEdges G b w j)
    (hx : w j ∈ M) (hy : w (j+1) ∈ M)
    (far : ∀ x ∈ M, farFrom G b c (2*R+3) x) :
    ∀ u ∈ seen H (insert b M) R, Safe G b c R u := by
  have hm : ∀ u ∈ insert b M, u ≠ b → farFrom G b c (2*R+3) u :=
    fun u hu ub => far u ((Set.mem_insert_iff.mp hu).resolve_left ub)
  obtain ⟨out,inside,_,cov⟩ := tether_separation (R := R) conn h hj he
    (Set.mem_insert b M) (Set.mem_insert_of_mem b hx) (Set.mem_insert_of_mem b hy)
    hm (by omega)
  intro u hu
  rcases cov u hu with ho | hin
  · rcases out u ho with rfl | ⟨fb,fc⟩
    · exact .inl (by rw [dist_self]; omega)
    · exact .inr ⟨by omega,by omega⟩
  · exact .inl (inside u hin).2

private lemma patch_far (h : farFrom G b c (R+3) x) : patch G b R f x = x :=
  ite_eq_right (by have := h.1; omega)

private lemma outside {x y : V} (hx : G.dist b x ≤ R+1) (hy : R+3 ≤ G.dist b y) :
    ¬G.Adj x y := by
  intro xy
  have hh := xy.reachable.dist_triangle_right b
  rw [dist_eq_one_iff_adj.mpr xy] at hh
  omega

private lemma old_map {l r l' r' : V}
    (m : EndMap G color R b a l r c d l' r' f g) :
    let p := patch G b R f
    (∀ x, Safe G b c R x → patch G c R g (p x) = x) ∧
    (∀ x, Safe G b c R x → color (p x) = color x) ∧
    (∀ x y, Safe G b c R x → Safe G b c R y → (G.Adj x y ↔ G.Adj (p x) (p y))) := by
  have cross {x y : V} (hx : G.dist b x ≤ R+1) (hy : farFrom G b c (R+3) y) :
      G.Adj x y ↔ G.Adj (patch G b R f x) (patch G b R f y) := by
    rw [patch_far hy,patch,ite_eq_left hx]
    have hc : G.dist c (f x) ≤ R+1 := (m.depth x (by omega)).le.trans hx
    exact iff_of_false (outside hx hy.1) (outside hc hy.2)
  refine ⟨?_,?_,?_⟩
  · rintro x (hx | hx)
    · have hc : G.dist c (f x) ≤ R+1 := (m.depth x (by omega)).le.trans hx
      simp only [patch, ite_eq_left hx, ite_eq_left hc]
      exact m.left x (by omega)
    · rw [patch_far hx]
      exact patch_far ⟨hx.2,hx.1⟩
  · rintro x (hx | hx)
    · rw [patch,ite_eq_left hx]
      exact m.colors _ (by omega)
    · rw [patch_far hx]
  · rintro x y (hx | hx) (hy | hy)
    · simp only [patch,ite_eq_left hx,ite_eq_left hy]
      exact m.adj x y (by omega) (by omega)
    · exact cross hx hy
    · exact (adj_comm (G := G) (u := x) (v := y)).trans
        ((cross hy hx).trans (G.adj_comm _ _))
    · rw [patch_far hx,patch_far hy]

private lemma maps_seen {S S' : Set V} {p : V → V} (hs : Set.MapsTo p S S')
    (adj : ∀ x ∈ seen H S R, ∀ y ∈ seen H S R, H.Adj x y → H'.Adj (p x) (p y)) :
    Set.MapsTo p (seen H S R) (seen H' S' R) := by
  rintro x ⟨z,hz,path,hl⟩
  refine ⟨p z,hs hz,?_⟩
  suffices ∃ t : H'.Walk (p x) (p z), t.length = path.length by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,ht.le.trans hl⟩
  induction path with
  | nil => exact ⟨.nil,rfl⟩
  | cons h t ih =>
    have ht : t.length ≤ R := (Nat.le_succ _).trans hl
    obtain ⟨r,hr⟩ := ih hz ht
    exact ⟨.cons (adj _ ⟨_,hz,.cons h t,hl⟩ _ ⟨_,hz,t,ht⟩ h) r,
      by rw [Walk.length_cons,Walk.length_cons,hr]⟩

private lemma transport_one (conn : G.Connected) (h : Rail G b a w L)
    (hj : j < L) (he : H.edgeSet = railEdges G b w j)
    (he' : H'.edgeSet = railEdges G c w' k)
    (p0 : w' k = w (j+1)) (p1 : w' (k+1) = w j)
    (hx : w j ∈ M) (hy : w (j+1) ∈ M)
    (far : ∀ u ∈ M, farFrom G b c (2*R+3) u)
    (m : EndMap G color R b a (w 0) (w 1) c d (w' 0) (w' 1) f g) :
    let p := patch G b R f
    let S := seen H (insert b M) R
    p b = c ∧ (∀ x ∈ M, p x = x) ∧
    Set.MapsTo p S (seen H' (insert c M) R) ∧
    (∀ u ∈ S, patch G c R g (p u) = u) ∧
    (∀ u ∈ S, color (p u) = color u) ∧
    (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ H'.Adj (p u) (p v)) := by
  let p := patch G b R f
  have hb : p b = c := by simp [p,patch,m.center]
  have hf (x) (hxm : x ∈ M) : farFrom G b c (R+3) x := by
    obtain ⟨u,v⟩ := far x hxm
    exact ⟨by omega,by omega⟩
  have fix (x) (hxm : x ∈ M) : p x = x := patch_far (hf x hxm)
  have hsafe := safe_seen conn h hj he hx hy far
  obtain ⟨inv,col,adj⟩ := old_map m
  have hc : Safe G b c R b := Or.inl (by simp)
  have h₀ : G.dist b (w 0) ≤ R+1 := by
    rw [dist_eq_one_iff_adj.mpr ((h.center (w 0)).mpr (.inr (.inl rfl)))]
    omega
  have h₁ : G.dist b (w 1) ≤ R+1 := by
    rw [dist_eq_one_iff_adj.mpr ((h.center (w 1)).mpr (.inr (.inr rfl)))]
    omega
  have l : p (w 0) = w' 0 := by rw [show p = patch G b R f from rfl,patch,ite_eq_left h₀,m.pendant]
  have r : p (w 1) = w' 1 := by rw [show p = patch G b R f from rfl,patch,ite_eq_left h₁,m.mouth]
  have inj {u v} (hu : Safe G b c R u) (hv : Safe G b c R v) : p u = p v ↔ u = v := by
    refine ⟨fun eq => ?_, congrArg p⟩
    exact (inv _ hu).symm.trans ((congrArg (patch G c R g) eq).trans (inv _ hv))
  have changed (u) (hu : u ∈ seen H (insert b M) R)
      (v) (hv : v ∈ seen H (insert b M) R) : H.Adj u v ↔ H'.Adj (p u) (p v) := by
    have su := hsafe u hu
    have sv := hsafe v hv
    have eq {x y} (sx : Safe G b c R x) (sy : Safe G b c R y) :
        s(p u,p v) = s(p x,p y) ↔ s(u,v) = s(x,y) := by
      rw [Sym2.eq_iff, Sym2.eq_iff, inj su sx, inj sv sy, inj su sy, inj sv sx]
    have sx : Safe G b c R (w j) := .inr (hf _ hx)
    have sy : Safe G b c R (w (j+1)) := .inr (hf _ hy)
    have sl : Safe G b c R (w 0) := .inl h₀
    have sr : Safe G b c R (w 1) := .inl h₁
    have px : p (w j) = w' (k+1) := (fix _ hx).trans p1.symm
    have py : p (w (j+1)) = w' k := (fix _ hy).trans p0.symm
    rw [← H.mem_edgeSet, ← H'.mem_edgeSet, he, he']
    simp only [railEdges, railBase, Set.mem_ofPred_eq, ← px, ← py, ← hb, ← l, ← r,
      ne_eq, eq hc sx, eq hc sy, eq sy sx, eq sl sr, eq hc sl, eq hc sr,mem_edgeSet]
    have ha : G.Adj u v ↔ G.Adj (p u) (p v) := adj _ _ su sv
    rw [Sym2.eq_swap (a := w (j+1)) (b := w j), ha, or_left_comm]
  refine ⟨hb,fix,?_,fun u hu => inv _ (hsafe u hu),fun u hu => col _ (hsafe u hu),changed⟩
  apply maps_seen _ (fun x hx y hy => (changed x hx y hy).mp)
  intro x hxm
  rcases Set.mem_insert_iff.mp hxm with rfl | hm
  · exact Set.mem_insert_iff.mpr (.inl hb)
  · exact Set.mem_insert_iff.mpr (.inr ((fix x hm).symm ▸ hm : p x ∈ M))

/-- Opposite travellers subdivide the same central edge with reversed
    ordering. The induced coloured views agree, with all common marks fixed.
    The only matching data supplied are from the unedited input. -/
theorem transport_views (conn : G.Connected) (h : Rail G b a w L) (h' : Rail G c d w' L')
    (hj : j < L) (hk : k < L')
    (he : H.edgeSet = railEdges G b w j) (he' : H'.edgeSet = railEdges G c w' k)
    (p0 : w' k = w (j+1)) (p1 : w' (k+1) = w j)
    (hx : w j ∈ M) (hy : w (j+1) ∈ M)
    (far : ∀ u ∈ M, farFrom G b c (2*R+3) u)
    (m : EndMap G color R b a (w 0) (w 1) c d (w' 0) (w' 1) f g)
    (m' : EndMap G color R c d (w' 0) (w' 1) b a (w 0) (w 1) g f) :
    ∃ p : V → V, p b = c ∧ (∀ x ∈ M, p x = x) ∧
      ViewMap H H' color color (insert b M) (insert c M) R p := by
  obtain ⟨hb,fix,pmap,pinv,col,adj⟩ := transport_one conn h hj he he' p0 p1 hx hy far m
  have far' : ∀ u ∈ M, farFrom G c b (2*R+3) u :=
    fun u hu => ⟨(far u hu).2,(far u hu).1⟩
  obtain ⟨_,_,gmap,ginv,_,_⟩ := transport_one conn h' hk he' he p1.symm p0.symm
    (p0.symm ▸ hy) (p1.symm ▸ hx) far' m'
  refine ⟨_,hb,fix,⟨pmap,?_,?_⟩,col,adj⟩
  · intro x hx y hy eq
    exact (pinv x hx).symm.trans ((congrArg (patch G c R g) eq).trans (pinv y hy))
  · exact fun x hx => ⟨_,gmap hx,ginv x hx⟩

end PhysicsLab.Repair
