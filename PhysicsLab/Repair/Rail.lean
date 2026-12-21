import PhysicsLab.Repair.GraphEdits

/-! Construct the actual exchanges needed for marker transport.
    The state formula records the rail edge subdivided after every step. -/

namespace PhysicsLab.Repair

open SimpleGraph
open scoped Classical

variable {V C : Type*} {D L : ℕ} {G F : SimpleGraph V} {a b : V} {w : ℕ → V}

/-- A pendant triangle b,a,w(0) with a simple continuation w(1),...,w(L).
    In F3 the geodesic starts b,w(1),...,w(L). -/
structure Rail (G : SimpleGraph V) (b a : V) (w : ℕ → V) (L : ℕ) : Prop where
  length : 1 ≤ L
  distinct : Set.InjOn w (Set.Iic L)
  skips : ∀ i ≤ L, b ≠ w i ∧ a ≠ w i
  center : ∀ x, G.Adj b x ↔ x = a ∨ x = w 0 ∨ x = w 1
  anchor : ∀ x, G.Adj a x ↔ x = b ∨ x = w 0
  pendant : ∀ x, G.Adj (w 0) x ↔ x = b ∨ x = a
  links : ∀ i, 1 ≤ i → i < L → G.Adj (w i) (w (i+1))

/-- Remove the travelling vertex from the initial path, retaining its
    attachment to a. The new link from w(0) to w(1) completes the rail. -/
def railBase (G : SimpleGraph V) (b : V) (w : ℕ → V) : Set (Sym2 V) :=
  {e | e = s(w 0,w 1) ∨ (e ∈ G.edgeSet ∧ e ≠ s(b,w 0) ∧ e ≠ s(b,w 1))}

/-- Subdivide the i-th rail edge with b. At i=0 this restores G. -/
def railEdges (G : SimpleGraph V) (b : V) (w : ℕ → V) (i : ℕ) : Set (Sym2 V) :=
  {e | e = s(b,w i) ∨ e = s(b,w (i+1)) ∨
    (e ∈ railBase G b w ∧ e ≠ s(w i,w (i+1)))}

private lemma rail_start (h : Rail G b a w L) : G.edgeSet = railEdges G b w 0 := by
  have left : s(b,w 0) ∈ G.edgeSet := (h.center _).mpr (.inr (.inl rfl))
  have right : s(b,w 1) ∈ G.edgeSet := (h.center _).mpr (.inr (.inr rfl))
  have no : s(w 0,w 1) ∉ G.edgeSet := by
    rw [mem_edgeSet,h.pendant]
    exact not_or.mpr ⟨(h.skips 1 h.length).1.symm, (h.skips 1 h.length).2.symm⟩
  ext e
  simp only [railEdges, railBase, Set.mem_ofPred_eq, Nat.zero_add]
  grind only

private lemma rail_facts (h : Rail G b a w L) {i : ℕ} (hi : i < L) :
    s(w i,w (i+1)) ∈ railBase G b w ∧
    s(b,w (i+1)) ∉ railBase G b w := by
  have hb := (h.skips i hi.le).1
  have hb' := (h.skips (i+1) hi).1
  have b0 := (h.skips 0 (Nat.zero_le L)).1
  have b1 := (h.skips 1 h.length).1
  constructor
  · by_cases iz : i = 0
    · exact Or.inl (by subst i; rfl)
    refine Or.inr ⟨h.links i (by omega) hi, ?_, ?_⟩ <;> intro hne <;>
      rcases Sym2.eq_iff.mp hne with he | he <;> grind only
  · intro he
    rcases he with he | ⟨he,n0,n1⟩
    · simp only [Sym2.eq_iff] at he
      grind only
    · rcases (h.center (w (i+1))).mp he with e | e | e
      · exact (h.skips _ hi).2 e.symm
      · exact n0 (by rw [e])
      · exact n1 (by rw [e])

variable [Fintype V]

private lemma exchange_realize (hG : G.Connected) (cap : ∀ x, G.degree x ≤ D)
    {x y z : V} (nd : [x,b,y,z].Nodup)
    (xb : G.Adj x b) (by' : G.Adj b y) (zy : G.Adj z y)
    (nxy : ¬G.Adj x y) (nzb : ¬G.Adj z b) :
    ∃ F : SimpleGraph V, F.Connected ∧ (∀ u, F.degree u ≤ D) ∧ Exchange G F x b y z := by
  have hnd := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true, not_or] at hnd
  simp only [← ne_eq] at hnd
  obtain ⟨⟨xb',xy',xz'⟩,⟨byy,bz⟩,yz⟩ := hnd
  let S : Set (Sym2 V) := {e | e = s(x,y) ∨ e = s(z,b) ∨
    (e ∈ G.edgeSet ∧ e ≠ s(x,b) ∧ e ≠ s(z,y))}
  obtain ⟨F, hf⟩ : ∃ F, F = fromEdgeSet S := ⟨_,rfl⟩
  have row (u v : V) : F.Adj u v ↔ s(u,v) = s(x,y) ∨ s(u,v) = s(z,b) ∨
      (G.Adj u v ∧ s(u,v) ≠ s(x,b) ∧ s(u,v) ≠ s(z,y)) := by
    rw [hf, fromEdgeSet_adj]
    apply and_iff_left_of_imp
    intro h
    rcases h with h | h | ⟨h,_⟩
    · simp only [Sym2.eq_iff] at h
      grind only
    · simp only [Sym2.eq_iff] at h
      grind only
    · exact h.ne
  have xy : F.Adj x y := (row _ _).mpr (.inl rfl)
  have zb : F.Adj z b := (row _ _).mpr (.inr (.inl rfl))
  have fy : F.Adj b y := by simp [row,by',xb'.symm,bz,byy,xy'.symm,yz]
  have repl {u v : V} (huv : G.Adj u v) : F.Reachable u v := by
    by_cases e : s(u,v) = s(x,b)
    · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact xy.reachable.trans fy.symm.reachable
      · exact fy.reachable.trans xy.symm.reachable
    by_cases d : s(u,v) = s(z,y)
    · rcases Sym2.eq_iff.mp d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact zb.reachable.trans fy.reachable
      · exact fy.symm.reachable.trans zb.symm.reachable
    exact ((row _ _).mpr (.inr (.inr ⟨huv,e,d⟩))).reachable
  have conn : F.Connected := by
    have := hG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (repl h).trans ih
  have bound (u : V) : F.degree u ≤ D := by
    have changed {i j k : V} (old : G.Adj i j) (no : ¬G.Adj i k)
        (hr : ∀ v, F.Adj i v ↔ v = k ∨ (v ≠ j ∧ G.Adj i v)) : F.degree i ≤ D := by
      have eq : F.neighborFinset i = insert k ((G.neighborFinset i).erase j) := by
        ext v
        rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, hr]
      have nk : k ∉ (G.neighborFinset i).erase j :=
        fun hk => no ((G.mem_neighborFinset i k).mp (Finset.mem_of_mem_erase hk))
      rw [← card_neighborFinset_eq_degree, eq, Finset.card_insert_of_notMem nk,
        Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr old),
        card_neighborFinset_eq_degree]
      exact cap i
    by_cases hx : u = x
    · subst u; apply changed xb nxy; intro v; simp [row, xb', xy', xz', and_comm]
    by_cases hb : u = b
    · subst u
      apply changed xb.symm (fun h => nzb h.symm)
      intro v
      simp [row, xb'.symm, byy, bz, and_comm]
    by_cases hy : u = y
    · subst u
      apply changed zy.symm (fun h => nxy h.symm)
      intro v
      simp [row, xy'.symm, byy.symm, yz, and_comm]
    by_cases hz : u = z
    · subst u; apply changed zy nzb; intro v; simp [row, xz'.symm, bz.symm, yz.symm, and_comm]
    have eq : F.neighborFinset u = G.neighborFinset u := by
      ext v
      simp [row, hx, hb, hy, hz]
    rw [← card_neighborFinset_eq_degree, eq, card_neighborFinset_eq_degree]
    exact cap u
  refine ⟨F,conn,bound,nd,by',fy,?_,?_⟩
  · ext ⟨u,v⟩
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_edgeSet, row]
    tauto
  · have e₁ : s(x,b) ∈ G.edgeSet := xb
    have e₂ : s(z,y) ∈ G.edgeSet := zy
    have e₃ : s(x,y) ∉ G.edgeSet := nxy
    have e₄ : s(z,b) ∉ G.edgeSet := nzb
    ext ⟨u,v⟩
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      F.mem_edgeSet, row, ← G.mem_edgeSet]
    grind only

private lemma subdivide_step (P : Set (Sym2 V))
    (hG : G.Connected) (cap : ∀ x, G.degree x ≤ D) {x y z : V}
    (nd : [x,b,y,z].Nodup) (xy : s(x,y) ∈ P) (yz : s(y,z) ∈ P)
    (nx : s(b,x) ∉ P) (nz : s(b,z) ∉ P)
    (old : G.edgeSet = {e | e = s(b,x) ∨ e = s(b,y) ∨ (e ∈ P ∧ e ≠ s(x,y))}) :
    ∃ F : SimpleGraph V, F.Connected ∧ (∀ u, F.degree u ≤ D) ∧
      Exchange G F x b y z ∧
      F.edgeSet = {e | e = s(b,y) ∨ e = s(b,z) ∨ (e ∈ P ∧ e ≠ s(y,z))} := by
  have hnd := nd
  simp at hnd
  have xb : G.Adj x b := by rw [adj_comm, ← mem_edgeSet,old]; exact .inl rfl
  have by' : G.Adj b y := by rw [← mem_edgeSet,old]; exact .inr (.inl rfl)
  have sep : s(y,z) ≠ s(x,y) := by simp; grind only
  have zy : G.Adj z y := by
    rw [adj_comm, ← mem_edgeSet,old]
    exact .inr (.inr ⟨yz,sep⟩)
  have nxy : ¬ G.Adj x y := by
    rw [← mem_edgeSet,old]
    simp only [Set.mem_ofPred_eq, Sym2.eq_iff]
    grind only
  have nzb : ¬ G.Adj z b := by
    rw [adj_comm, ← mem_edgeSet,old]
    simp only [Set.mem_ofPred_eq, nz, Sym2.eq_iff]
    grind only
  obtain ⟨F,conn,capF,sw⟩ := exchange_realize hG cap nd xb by' zy nxy nzb
  refine ⟨F,conn,capF,sw,?_⟩
  have d₁ : s(b,y) ≠ s(b,x) := by simp; grind only
  have d₂ : s(b,y) ≠ s(y,z) := by simp; grind only
  rw [sw.2.2.2.1,old,Sym2.eq_swap (a := x) (b := b),Sym2.eq_swap (a := z) (b := y),
    Sym2.eq_swap (a := z) (b := b)]
  ext e
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  grind only

/-- Data of an actual intermediate move in the path. Its index starts
    at zero, so the first exchange acts on w(0), b, w(1), w(2). -/
def RailStep (X : Network V C D) (b : V) (w : ℕ → V) (i : ℕ) (e : Move V C D) : Prop :=
  e.val.1.val.2 = X.val.2 ∧
  e.val.1.val.1.edgeSet = railEdges X.val.1 b w i ∧
  Exchange e.val.1.val.1 e.val.2.val.1 (w i) b (w (i+1)) (w (i+2)) ∧
  e.val.2.val.1.edgeSet = railEdges X.val.1 b w (i+1)

private lemma advance {X : Network V C D} (h : Rail X.val.1 b a w L)
    (Y : Network V C D) (i : ℕ) (hi : i+2 ≤ L)
    (col : Y.val.2 = X.val.2) (st : Y.val.1.edgeSet = railEdges X.val.1 b w i) :
    ∃ e : Move V C D, e.val.1 = Y ∧ RailStep X b w i e := by
  have nd : [w i,b,w (i+1),w (i+2)].Nodup := by
    have ne {j k : ℕ} (hj : j ≤ L) (hk : k ≤ L) (jk : j ≠ k) : w j ≠ w k :=
      fun he => jk (h.distinct hj hk he)
    have d := ne (show i ≤ L by omega) (show i+1 ≤ L by omega) (by omega)
    have d' := ne (show i ≤ L by omega) hi (by omega)
    have d'' := ne (show i+1 ≤ L by omega) hi (by omega)
    simp [d,d',d'',(h.skips i (by omega)).1.symm,(h.skips (i+1) (by omega)).1,
      (h.skips (i+2) hi).1]
  have nx : s(b,w i) ∉ railBase X.val.1 b w := by
    cases i with
    | zero =>
      have d := (h.skips 1 h.length).1
      simp [railBase,d,(h.skips 0 (Nat.zero_le L)).1]
    | succ i => exact (rail_facts h (i := i) (by omega)).2
  obtain ⟨F,conn,cap,sw,hF⟩ := subdivide_step (railBase X.val.1 b w)
    Y.property.1 Y.property.2 nd (rail_facts h (i := i) (by omega)).1
    (rail_facts h (i := i+1) hi).1 nx (rail_facts h (i := i+1) hi).2 st
  let Z : Network V C D := ⟨(F,Y.val.2),conn,cap⟩
  let e : Move V C D := ⟨(Y,Z),rfl,Or.inl ⟨_,_,_,_,sw⟩⟩
  exact ⟨e,rfl,col,st,sw,hF⟩

/-- F3 transport. Every simple continuation of a pendant marker gives
    a colour-preserving path of L−1 actual edits. Both the terminal state
    and each intermediate exchange are specified relative to the input. -/
theorem rail_transport (q : Move V C D → ℝ) (hq : ∀ e, 0 < q e)
    (X : Network V C D) (h : Rail X.val.1 b a w L) :
    ∃ (Y : Network V C D) (p : List (Move V C D)),
      Chain (graphChannels q hq) X p Y ∧ p.length = L - 1 ∧
      Y.val.2 = X.val.2 ∧ Y.val.1.edgeSet = railEdges X.val.1 b w (L - 1) ∧
      ∀ i < L - 1, ∃ e, p[i]? = some e ∧ RailStep X b w i e := by
  have go (m k : ℕ) (Z : Network V C D) (hk : k + m < L)
      (cz : Z.val.2 = X.val.2) (sz : Z.val.1.edgeSet = railEdges X.val.1 b w k) :
      ∃ (Y : Network V C D) (p : List (Move V C D)),
        Chain (graphChannels q hq) Z p Y ∧ p.length = m ∧
        Y.val.2 = X.val.2 ∧ Y.val.1.edgeSet = railEdges X.val.1 b w (k + m) ∧
        ∀ i < m, ∃ e, p[i]? = some e ∧ RailStep X b w (k + i) e := by
    induction m generalizing k Z with
    | zero => exact ⟨Z,[],.nil _,rfl,cz,sz,by simp⟩
    | succ m ih =>
      obtain ⟨e,he,step⟩ := advance h Z k (by omega) cz sz
      obtain ⟨Y,p,chain,len,cy,sy,vis⟩ := ih (k+1) e.val.2 (by omega)
        (e.property.1.symm.trans step.1) step.2.2.2
      subst Z
      refine ⟨Y,e::p,.cons e chain,by simp [len],cy,?_,?_⟩
      · rwa [show k + m.succ = k + 1 + m by omega]
      intro i hi
      cases i with
      | zero => exact ⟨e,rfl,step⟩
      | succ i =>
        obtain ⟨d,hd,sd⟩ := vis i (by omega)
        rw [show k + i.succ = k + 1 + i by omega]
        exact ⟨d,hd,sd⟩
  have hl := h.length
  simpa only [Nat.zero_add] using go (L-1) 0 X (by omega) rfl (rail_start h)

end PhysicsLab.Repair
