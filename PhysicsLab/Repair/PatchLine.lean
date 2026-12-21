import PhysicsLab.Repair.Attachment

/-! The attachment move takes any connected patch to a
    reachable edge minimum where the induced graph is a spanning path. -/

namespace PhysicsLab.Repair

open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V C : Type*} {S : Finset V} {G : SimpleGraph V} {p : ℕ → V} {L D : ℕ}

structure Segment (S : Finset V) (G : SimpleGraph V) (p : ℕ → V) (L : ℕ) : Prop where
  mem : ∀ i, i ≤ L → p i ∈ S
  inj : ∀ {i j}, i ≤ L → j ≤ L → p i = p j → i = j
  bond : ∀ i, i < L → G.Adj (p i) (p (i+1))

/-- All patch vertices and precisely the internal bonds, listed in path order.
    There is no restriction on the values of p beyond the last index. -/
structure PatchLine (S : Finset V) (G : SimpleGraph V) (p : ℕ → V) (L : ℕ)
    : Prop extends Segment S G p L where
  onto : ∀ x ∈ S, ∃ i, i ≤ L ∧ p i = x
  consecutive : ∀ i j, i ≤ L → j ≤ L → G.Adj (p i) (p j) → i+1 = j ∨ j+1 = i
  size : S.card = L+1

private lemma Segment.count (a : Segment S G p L) : ((range (L+1)).image p).card = L+1 := by
  rw [card_image_of_injOn,card_range]
  intro i hi j hj e
  exact a.inj (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) e

private lemma Segment.sub (a : Segment S G p L) : (range (L+1)).image p ⊆ S := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact a.mem i (Nat.le_of_lt_succ (mem_range.mp hi))

private lemma Segment.append (a : Segment S G p L) {x : V} (hx : x ∈ S)
    (outside : ∀ k, k ≤ L → x ≠ p k) (edge : G.Adj (p L) x) :
    ∃ q, Segment S G q (L+1) := by
  let q := fun k => if k ≤ L then p k else x
  have eq (k : ℕ) (hk : k ≤ L) : q k = p k := by simp [q,hk]
  have last : q (L+1) = x := by simp [q]
  refine ⟨q,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ L
    · rw [eq i h]; exact a.mem _ h
    · rw [show i = L+1 by omega,last]; exact hx
  · intro i j hi hj e
    by_cases h : i ≤ L
    · rw [eq i h] at e
      by_cases g : j ≤ L
      · rw [eq j g] at e
        exact a.inj h g e
      rw [show j = L+1 by omega,last] at e
      exact (outside _ h e.symm).elim
    rw [show i = L+1 by omega,last] at e
    by_cases g : j ≤ L
    · rw [eq j g] at e; exact (outside _ g e).elim
    omega
  · intro i hi
    rw [eq i (by omega)]
    by_cases h : i < L
    · rw [eq (i+1) h]; exact a.bond _ h
    rw [show i = L by omega,last]
    exact edge

variable [Fintype V] {X Y : Network V C D}

/-- For x outside the segment we can advance all the way to the end.
    For x at position j the same argument works up to j−2. -/
private lemma move_to (hD : 3 ≤ D) (hc : Inside S X.val.1) (hY : PatchMin S X Y)
    (a : Segment S Y.val.1 p L) {i m : ℕ} (hi : i ≤ m) (hm : m ≤ L)
    {x : V} (edge : Y.val.1.Adj (p i) x)
    (apart : ∀ k, k ≤ m+1 → k ≤ L → x ≠ p k) :
    ∃ Z, PatchMin S X Z ∧ Segment S Z.val.1 p L ∧ Z.val.1.Adj (p m) x := by
  let P (k : ℕ) := ∃ Z, PatchMin S X Z ∧ Segment S Z.val.1 p L ∧ Z.val.1.Adj (p k) x
  have initial : P i := ⟨Y,hY,a,edge⟩
  let k := Nat.findGreatest P m
  have km : k ≤ m := Nat.findGreatest_le _
  have hk : P k := Nat.findGreatest_spec hi initial
  by_cases eq : k = m
  · exact eq ▸ hk
  obtain ⟨W,hw,line,bx⟩ := hk
  have kl : k < L := by omega
  let T : Finset V := {p k, p (k+2)}
  have ht : T.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨Z,_,hz,rx,keep,_⟩ := advance_attachment hD S X W hc hw
    (line.mem k kl.le) (line.mem _ kl) (line.bond k kl) bx (apart _ (by omega) kl)
    T ht (by simp [T])
  refine (Nat.findGreatest_is_greatest (P := P) (n := m) (k := k+1)
    (Nat.lt_succ_self k) (by omega) ⟨Z,hz,⟨line.mem,line.inj,?_⟩,rx⟩).elim
  intro j hj
  refine keep _ _ (line.bond j hj) ?_ ?_ ?_
  · intro e
    rcases Sym2.eq_iff.mp e with ⟨ex,eb⟩ | ⟨eb,ex⟩
    · have := line.inj hj kl.le eb
      exact apart _ (by omega) hj.le ex.symm
    · have := line.inj hj.le kl.le eb
      exact apart _ (by omega) hj ex.symm
  · intro e
    have := line.inj hj.le kl e
    rw [show j+1 = k+2 by omega]
    simp [T]
  · intro e
    have := line.inj hj kl e
    rw [show j = k by omega]
    simp [T]

private lemma no_gap (hD : 3 ≤ D) (hc : Inside S X.val.1) (hY : PatchMin S X Y)
    (a : Segment S Y.val.1 p L) {i j : ℕ} (ij : i < j) (jl : j ≤ L)
    (edge : Y.val.1.Adj (p i) (p j)) : i+1 = j := by
  by_contra gap
  obtain ⟨Z,hz,line,bx⟩ := move_to hD hc hY a (m := j-2) (by omega) (by omega)
    edge (fun k hk kl e => by have := a.inj jl kl e; omega)
  have no := ((patch_minimum S X hc).2 Z hz).2
  have d : j-2 < L := by omega
  have d' : j-2+1 < L := by omega
  have last := line.bond _ d'
  rw [show j-2+1+1 = j by omega] at last
  exact no _ (line.mem _ d.le) _ (line.mem _ d) (line.bond _ d) _ bx last

private lemma spans (hD : 3 ≤ D) (hc : Inside S X.val.1) (hY : PatchMin S X Y)
    (a : Segment S Y.val.1 p L)
    (maximal : ∀ Z, PatchMin S X Z → ∀ q, ¬ Segment S Z.val.1 q (L+1)) :
    ∀ x ∈ S, ∃ i, i ≤ L ∧ p i = x := by
  let visited := fun x => ∃ i, i ≤ L ∧ p i = x
  have closed (x : V) (hx : x ∈ S) (y : V) (edge : Y.val.1.Adj x y)
      (hy : visited y) : visited x := by
    obtain ⟨i,hi,rfl⟩ := hy
    by_contra out
    have apart : ∀ k, k ≤ L → x ≠ p k := fun k hk e => out ⟨k,hk,e.symm⟩
    obtain ⟨Z,hz,line,bx⟩ := move_to hD hc hY a hi le_rfl edge.symm
      (fun k _ => apart k)
    obtain ⟨q,hl⟩ := line.append hx apart bx
    exact maximal Z hz q hl
  let H := Y.val.1.induce (S : Set V)
  have along {u v : (S : Set V)} (w : H.Walk u v) : visited v.val → visited u.val := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun hv => closed _ (Subtype.property _) _ e (ih hv)
  intro x hx
  have conn : H.Connected := ((patch_minimum S X hc).2 Y hY).1
  obtain ⟨w⟩ := conn ⟨x,hx⟩ ⟨p 0,a.mem 0 (Nat.zero_le _)⟩
  exact along w ⟨0,Nat.zero_le _,rfl⟩

/-- At some reachable minimum all edges within the patch form one path.
    The entire network remains connected, with the original degree cap. -/
theorem patch_line (hD : 3 ≤ D) (S : Finset V) (X : Network V C D)
    (hc : Inside S X.val.1) :
    ∃ Y p L, PatchMin S X Y ∧ PatchLine S Y.val.1 p L := by
  let P (m : ℕ) := ∃ Y p, PatchMin S X Y ∧ Segment S Y.val.1 p m
  obtain ⟨W,hw⟩ := (patch_minimum S X hc).1
  obtain ⟨x,hx⟩ := hc.nonempty
  have zero : P 0 := ⟨W,fun _ => x,hw,fun _ _ => hx,by intros; omega,by intros; omega⟩
  let L := Nat.findGreatest P S.card
  have hl : P L := Nat.findGreatest_spec (Nat.zero_le _) zero
  obtain ⟨Y,p,hy,line⟩ := hl
  have cap : L+1 ≤ S.card := line.count ▸ card_le_card line.sub
  have maxL (Z) (hz : PatchMin S X Z) (q) (a : Segment S Z.val.1 q (L+1)) : False :=
    Nat.findGreatest_is_greatest (P := P) (n := S.card) (Nat.lt_succ_self L) cap
      ⟨Z,q,hz,a⟩
  have onto := spans hD hc hy line maxL
  refine ⟨Y,p,L,hy,line,onto,?_,?_⟩
  · intro i j hi hj e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact .inl (no_gap hD hc hy line lt hj e)
    · exact (e.ne (congrArg p eq)).elim
    · exact .inr (no_gap hD hc hy line gt hi e.symm)
  · have sub : S ⊆ (range (L+1)).image p := by
      intro y ey
      obtain ⟨i,hi,rfl⟩ := onto y ey
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
    exact le_antisymm ((card_le_card sub).trans line.count.le) cap

end
end PhysicsLab.Repair
