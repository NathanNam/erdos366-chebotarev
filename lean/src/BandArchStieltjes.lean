import PulsePNTBand

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def total (D : Mesh) (c : ℕ → ℝ) (φ : ℝ → ℝ) :=
  ∑ i ∈ range D.N, c i * (φ (D.z (i+1)) - φ (D.z i))

def samplesOn (D : Mesh) (c : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ i, i < D.N → ∀ u ∈ Set.Ico (D.z i) (D.z (i+1)), c i = f u

theorem zlt (D : Mesh) (hi : i < D.N) : D.z i < D.z (i+1) :=
  D.increasing (show i ≤ D.N by omega) (show i+1 ≤ D.N by omega) (Nat.lt_succ_self i)

theorem zle (D : Mesh) (hi : i ≤ D.N) : D.z 0 ≤ D.z i :=
  D.increasing.monotoneOn (Nat.zero_le _) hi (Nat.zero_le _)

theorem zend (D : Mesh) (hi : i ≤ D.N) : D.z i ≤ D.z D.N :=
  D.increasing.monotoneOn hi (show D.N ≤ D.N from le_rfl) hi

def mass (φ : ℝ → ℝ) (u v a b : ℝ) :=
  (φ (min v b) - φ (min v a)) - (φ (min u b) - φ (min u a))

theorem mass_sym (φ : ℝ → ℝ) (u v a b : ℝ) :
    mass φ u v a b = mass φ a b u v := by
  unfold mass
  rw [min_comm v b,min_comm u b,min_comm v a,min_comm u a]; ring

theorem mass_total (D : Mesh) (φ : ℝ → ℝ) (u v : ℝ) (hu : D.z 0 ≤ u) (hv : u ≤ v) :
    ∑ j ∈ range D.N, mass φ u v (D.z j) (D.z (j+1)) =
      φ (min v (D.z D.N)) - φ (min u (D.z D.N)) := by
  unfold mass
  rw [sum_sub_distrib,sum_range_sub (fun j => φ (min v (D.z j))),
    sum_range_sub (fun j => φ (min u (D.z j))),min_eq_right hu,
    min_eq_right (hu.trans hv)]
  ring

theorem lift_total (D E : Mesh) (h : E.z 0 ≤ D.z 0) (c : ℕ → ℝ) (φ : ℝ → ℝ) :
    total D c (fun u => φ (min u (E.z E.N))) =
      ∑ i ∈ range D.N, ∑ j ∈ range E.N,
        c i * mass φ (D.z i) (D.z (i+1)) (E.z j) (E.z (j+1)) := by
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,mass_total E φ _ _ (h.trans (zle D (mem_range.mp hi).le)) (zlt D (mem_range.mp hi)).le]

theorem compare_total {c d : ℕ → ℝ} {f : ℝ → ℝ} (h : D.z 0 = E.z 0)
    (hi : D.z D.N ≤ E.z E.N) (hd : samplesOn D c f) (he : samplesOn E d f)
    (φ : ℝ → ℝ) :
    total D c φ = total E d (fun t => φ (min t (D.z D.N))) := by
  have eq : total D c φ = total D c (fun u => φ (min u (E.z E.N))) := by
    apply sum_congr rfl
    intro i hi'
    have hz := mem_range.mp hi'
    dsimp only
    rw [min_eq_left ((zend D (show i+1 ≤ D.N from hz)).trans hi),min_eq_left ((zend D hz.le).trans hi)]
  rw [eq,lift_total D E h.ge,lift_total E D h.le, sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi' => ?_
  rw [mass_sym]
  have ht := zlt D (mem_range.mp hi')
  have hs := zlt E (mem_range.mp hj)
  by_cases h₁ : D.z (i+1) ≤ E.z j
  · simp [mass,min_eq_right h₁,min_eq_right (h₁.trans hs.le),
      min_eq_right (ht.le.trans h₁),min_eq_right ((ht.le.trans h₁).trans hs.le)]
  by_cases h₂ : E.z (j+1) ≤ D.z i
  · simp [mass,min_eq_left h₂,min_eq_left (h₂.trans ht.le),
      min_eq_left (hs.le.trans h₂),min_eq_left ((hs.le.trans h₂).trans ht.le)]
  let t := max (D.z i) (E.z j)
  rw [hd i (mem_range.mp hi') t ⟨le_max_left ..,max_lt ht (lt_of_not_ge h₁)⟩,
    he j (mem_range.mp hj) t ⟨le_max_right ..,max_lt (lt_of_not_ge h₂) hs⟩]

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms mass_total
#print axioms compare_total
