import ExteriorTotal

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable [IsGalois ℚ K] {n : ℕ} {A : Station K M} {a b : ℕ → Prof K}

def bound (cap : ℕ) : ℝ := (cap:ℝ) * (1528*cap)

structure Control (A : Station K M) (cap n : ℕ) (a b : ℕ → Prof K) : Prop where
  aligned : ∀ t < n, ∀ {g d : Aut K} {i j : Port} {u v : ℝ},
    A.hit i g u → A.hit j d v → Related g d →
    pairLoss (a t g u) (b t g u) (a t d v) (b t d v) = 0
  ordered : ∀ t < n, ∀ {d : Aut K} {v : ℝ}, (∀ j, ¬ A.hit j d v) → a t d v ≤ b t d v
  buffer : ∀ t < n, ∀ {d : Aut K} {v : ℝ}, (∀ j, ¬ A.hit j d v) →
    cluster A.w A.T.root d → v < (M:ℝ)-1 → a t d v = b t d v
  mixed : ∀ {g d : Aut K} {i : Port} {u v : ℝ}, A.hit i g u → (∀ j, ¬ A.hit j d v) →
    (∑ t ∈ range n, pairLoss (a t g u) (b t g u) (a t d v) (b t d v)) ≤ bound cap

def Good (M : ℕ) (D : Mesh) (cap l m : ℕ) (z : ℝ) :=
  z = 0 ∨ Apart M D l m ∧ z ≤ bound cap

theorem Control.forward (hc : Control A cap n a b) (hD : A.Supports D X)
    {g d : Aut K} (hd : Related g d) {i : Port}
    (hl : l < D.N) (hi : A.hit i g (D.z l)) (hv : ∀ j, ¬ A.hit j d (D.z m)) :
    Good M D cap l m (∑ t ∈ range n, changeAt D g d (a t) (b t) l m) := by
  by_cases h : (M:ℝ)-1 ≤ D.z m
  · exact Or.inr ⟨Or.inl ⟨core_end hD hl hi,h⟩,hc.mixed hi hv⟩
  left
  refine sum_eq_zero fun t ht => ?_
  have he := hc.buffer t (mem_range.mp ht) hv (relevant hd hi) (lt_of_not_ge h)
  simp [changeAt,he,pairLoss_formula]

theorem Control.track (hc : Control A cap n a b) (hD : A.Supports D X)
    (g d : Aut K) (hd : Related g d) : Tracked M D (bound cap) n g d a b := by
  intro l hl m hm
  by_cases hi : ∃ i, A.hit i g (D.z l)
  · obtain ⟨i,hi⟩ := hi
    by_cases hj : ∃ j, A.hit j d (D.z m)
    · obtain ⟨j,hj⟩ := hj
      exact Or.inl (sum_eq_zero fun t ht => hc.aligned t (mem_range.mp ht) hi hj hd)
    · exact hc.forward hD hd hl hi (not_exists.mp hj)
  · by_cases hj : ∃ j, A.hit j d (D.z m)
    · obtain ⟨j,hj⟩ := hj
      have hw := hc.forward hD hd.flip hm hj (not_exists.mp hi)
      simp only [changes_flip (g:=d) (d:=g) (l:=m) (m:=l)] at hw
      rcases hw with h|⟨h,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨Or.symm h,e⟩
    exact Or.inl (sum_eq_zero fun t ht => pairLoss_exterior
      (by exact_mod_cast hc.ordered t (mem_range.mp ht) (not_exists.mp hi))
      (by exact_mod_cast hc.ordered t (mem_range.mp ht) (not_exists.mp hj)))

def rate (A : Station K M) (cap : ℕ) :=
  (population A:ℝ) * (768 * bound cap / ((M:ℝ)-1))

theorem Control.total (hc : Control A cap n a b) (hD : A.Supports D X)
    (hM : 385 ≤ (M:ℝ)) : (∑ t ∈ range n, loss D (a t) (b t)) ≤ rate A cap := by
  refine total_bound A hD.start hM (by unfold bound; positivity) a b (hc.track hD) ?_
  intro t ht g hg u
  exact hc.ordered t ht (fun i hi => hg ((A.selected g).mpr ⟨i.1,hi.1⟩))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms Control.forward
#print axioms Control.track
#print axioms Control.total
