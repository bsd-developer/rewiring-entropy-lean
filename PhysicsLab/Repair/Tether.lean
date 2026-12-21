import PhysicsLab.Repair.Rail
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Separate the two parts of a marked exchange view
    after cutting the moving vertex's bond to its original anchor. -/

namespace PhysicsLab.Repair

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {M : Set V} {R T L j : ℕ}
  {w : ℕ → V} {b a c : V}

/-- Walks are taken in the graph named here, including after disconnection. -/
def seen (G : SimpleGraph V) (M : Set V) (R : ℕ) : Set V :=
  {x | ∃ v ∈ M, ∃ p : G.Walk x v, p.length ≤ R}

/-- Both distances are in the original connected graph. -/
def farFrom (G : SimpleGraph V) (b c : V) (T : ℕ) (u : V) : Prop :=
  T ≤ G.dist b u ∧ T ≤ G.dist c u

private lemma spread (P : ℕ → V → Prop)
    (base : ∀ x ∈ M, P 0 x)
    (step : ∀ i < R, ∀ x y, H.Adj x y → P i y → P (i+1) x)
    (inc : ∀ i ≤ R, ∀ x, P i x → P R x) :
    ∀ x ∈ seen H M R, P R x := by
  rintro x ⟨z,hz,p,hp⟩
  apply inc _ hp
  induction p with
  | nil => exact base _ hz
  | cons h p ih =>
    rw [Walk.length_cons] at hp ⊢
    exact step _ hp _ _ h (ih hz (by omega))

private lemma enter_cut (hb : b ∈ M) (H : SimpleGraph V) (a : V) (R : ℕ) :
    ∀ x ∈ seen H M R,
      x ∈ seen (H.deleteEdges {s(b,a)}) M R ∨
      x ∈ seen (H.deleteEdges {s(b,a)}) {a} R := by
  let F := H.deleteEdges {s(b,a)}
  apply spread (fun i x => x ∈ seen F M i ∨ x ∈ seen F {a} i)
  · exact fun x hx => Or.inl ⟨x,hx,.nil,le_rfl⟩
  · intro i _ x y adj hy
    by_cases hit : s(x,y) = s(b,a)
    · rcases Sym2.eq_iff.mp hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl ⟨_,hb,.nil,Nat.zero_le _⟩
      · exact .inr ⟨_,rfl,.nil,Nat.zero_le _⟩
    have xy : F.Adj x y := deleteEdges_adj.mpr ⟨adj,hit⟩
    rcases hy with ⟨v,hv,p,hp⟩ | ⟨v,hv,p,hp⟩
    · exact .inl ⟨v,hv,.cons xy p,by rw [Walk.length_cons]; omega⟩
    · exact .inr ⟨v,hv,.cons xy p,by rw [Walk.length_cons]; omega⟩
  · rintro i hi x (⟨v,hv,p,hp⟩ | ⟨v,hv,p,hp⟩)
    · exact .inl ⟨v,hv,p,hp.trans hi⟩
    · exact .inr ⟨v,hv,p,hp.trans hi⟩

private lemma rail_adjacencies (h : Rail G b a w L) (hj : j < L)
    (he : H.edgeSet = railEdges G b w j) :
    let F := H.deleteEdges {s(b,a)}
    (∀ x, F.Adj b x → x = w j ∨ x = w (j+1)) ∧
    (∀ x y, F.Adj x y → x ≠ b → y ≠ b →
      G.Adj x y ∨ (G.dist b x = 1 ∧ G.dist b y = 1)) := by
  have b0 := (h.skips 0 (Nat.zero_le _)).1
  have b1 := (h.skips 1 h.length).1
  have a0 := (h.skips 0 (Nat.zero_le _)).2
  have a1 := (h.skips 1 h.length).2
  have bj := (h.skips j hj.le).1
  have bn := (h.skips (j+1) hj).1
  have ba := ((h.center _).mpr (.inl rfl)).ne
  constructor
  · intro x hx
    rw [deleteEdges_adj, ← mem_edgeSet,he] at hx
    simp only [railEdges,railBase,Set.mem_ofPred_eq,mem_edgeSet,h.center,
      Set.mem_singleton_iff,ne_eq,Sym2.eq_iff] at hx
    grind only
  · intro x y adj nx ny
    have old : s(x,y) ∈ H.edgeSet := (deleteEdges_adj.mp adj).1
    rw [he] at old
    rcases old with e | e | ⟨e | ⟨e,_⟩,_⟩
    · rcases Sym2.eq_iff.mp e with e | e
      · exact (nx e.1).elim
      · exact (ny e.2).elim
    · rcases Sym2.eq_iff.mp e with e | e
      · exact (nx e.1).elim
      · exact (ny e.2).elim
    · right
      rw [dist_eq_one_iff_adj,dist_eq_one_iff_adj,h.center,h.center]
      rcases Sym2.eq_iff.mp e with e | e <;> grind only
    · exact .inl e

/-- F3 cut estimate at a central site. T is a lower bound for the two old
    endpoint distances of all marked sites apart from b. The old shortest
    path supplies this bound in the application. In the cut graph the two
    pieces have disjoint radius-R views without any cross edge. Together
    they cover the full marked view before the cut. -/
theorem tether_separation (conn : G.Connected)
    (h : Rail G b a w L) (hj : j < L) (he : H.edgeSet = railEdges G b w j)
    (hb : b ∈ M) (hx : w j ∈ M) (hy : w (j+1) ∈ M)
    (far : ∀ u ∈ M, u ≠ b → farFrom G b c T u) (gap : 2*R+2 < T) :
    let F := H.deleteEdges {s(b,a)}
    (∀ u ∈ seen F M R, u = b ∨ farFrom G b c (T-R) u) ∧
    (∀ v ∈ seen F {a} R, v ≠ b ∧ G.dist b v ≤ R+1) ∧
    (∀ u ∈ seen F M R, ∀ v ∈ seen F {a} R, u ≠ v ∧ ¬F.Adj u v) ∧
    (∀ u ∈ seen H M R, u ∈ seen F M R ∨ u ∈ seen F {a} R) := by
  let F := H.deleteEdges {s(b,a)}
  obtain ⟨onB,other⟩ := rail_adjacencies h hj he
  have nb (v) (adj : F.Adj b v) : farFrom G b c T v := by
    apply far v _ adj.ne.symm
    rcases onB v adj with h | h <;> rwa [h]
  have unit (x y z : V) (adj : G.Adj x y) : G.dist z y ≤ G.dist z x + 1 := by
    have h' := conn.dist_triangle (u := z) (v := x) (w := y)
    rwa [dist_eq_one_iff_adj.mpr adj] at h'
  have outer (r : ℕ) (hr : r ≤ R+1) :
      ∀ u ∈ seen F M r, u = b ∨ farFrom G b c (T-r) u := by
    apply spread (fun i u => u = b ∨ farFrom G b c (T-i) u)
    · exact fun u hu => or_iff_not_imp_left.mpr (far u hu)
    · intro i hi x y adj sy
      by_cases xb : x = b
      · exact .inl xb
      right
      rcases sy with rfl | ⟨fb,fc⟩
      · obtain ⟨fb,fc⟩ := nb x adj.symm
        exact ⟨by omega, by omega⟩
      have yb : y ≠ b := by
        intro eq
        rw [eq,dist_self] at fb
        omega
      rcases other x y adj xb yb with old | ⟨_,bad⟩
      · have ub := unit x y b old
        have uc := unit x y c old
        exact ⟨by omega,by omega⟩
      · omega
    · rintro i hi x (eq | ⟨fb,fc⟩)
      · exact .inl eq
      · exact .inr ⟨by omega, by omega⟩
  have inner : ∀ v ∈ seen F {a} R, v ≠ b ∧ G.dist b v ≤ R+1 := by
    apply spread (fun i v => v ≠ b ∧ G.dist b v ≤ i+1)
    · rintro v (rfl : v = a)
      have ba := (h.center _).mpr (.inl rfl)
      exact ⟨ba.ne.symm,(dist_eq_one_iff_adj.mpr ba).le⟩
    · rintro i hi x y adj ⟨yb,dy⟩
      have xb : x ≠ b := by
        intro eq
        rw [eq] at adj
        have bad := (nb y adj).1
        omega
      refine ⟨xb,?_⟩
      rcases other x y adj xb yb with old | ⟨d,_⟩
      · have ub := unit y x b old.symm
        omega
      · omega
    · exact fun i hi x h' => ⟨h'.1,h'.2.trans (Nat.succ_le_succ hi)⟩
  refine ⟨outer R (by omega),inner,?_,enter_cut hb H a R⟩
  intro u hu v hv
  obtain ⟨ne,d⟩ := inner v hv
  have out : v ∉ seen F M (R+1) := by
    intro bad
    have lower := ((outer _ le_rfl v bad).resolve_left ne).1
    omega
  obtain ⟨z,hz,p,hp⟩ := hu
  constructor
  · rintro rfl
    exact out ⟨z,hz,p,by omega⟩
  · intro uv
    exact out ⟨z,hz,.cons uv.symm p,by rw [Walk.length_cons]; omega⟩

end PhysicsLab.Repair
