import CP11Mean
import ZeroScale

namespace Erdos366.ReturnGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Filter

/-- The comparison only uses the restriction of the library mean to bounded inputs. -/
def restrictMean {I : Type} (m : Mean I) : ZeroScale.Mean I where
  avg := fun f => m f
  const := m.const
  mono hf hg h := m.mono hf hg h
  shift {f} _ c := by rw [Mean.add,m.const]

/-- Dilation covariance in the reported units, for the same choice of mean. -/
theorem reported (s : Factor) (f : Factor → ℝ) (hf : Mean.Bdd f) :
    dilation (fun x => f (x*s) / s.val) = dilation f / s.val := by
  simp only [div_eq_inv_mul]
  rw [← dilation_invariant s f hf]
  exact map_smul dilation s.val⁻¹ (fun x => f (x*s))

/-- Either use integral domination system by system, or provide
boundedness and domination of the population average. -/
def Dominated {I : Type} (m : Mean I) (g : I → ℝ) (z : ℝ) : Prop :=
  (∀ i, g i ≤ z) ∨ (Mean.Bdd g ∧ m g ≤ z)

theorem population {I : Type} (m : Mean I) (f g : I → ℝ) (z k : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, f i ≤ g i + k) (dom : Dominated m g z) :
    Mean.Bdd f ∧ 0 ≤ m f ∧ m f ≤ z + k := by
  have upper : Mean.Bdd g ∧ m g ≤ z := by
    rcases dom with hd|hd
    · have b := Mean.Bdd.of_interval hg hd
      exact ⟨b,m.le_const b hd⟩
    exact hd
  obtain ⟨c,hc⟩ := upper.1
  have b := Mean.Bdd.of_interval hf (fun i =>
    (h i).trans (add_le_add_left (abs_le.mp (hc i)).2 k))
  have hk := m.mono b (upper.1.add (Mean.Bdd.const k)) h
  change m f ≤ m (fun i => g i + k) at hk
  rw [Mean.add,m.const] at hk
  exact ⟨b,m.nonneg b hf,hk.trans (add_le_add_left upper.2 k)⟩

/-- Equality for pure tap backgrounds cancels them before any estimate.
No assumption about the sign of the background value is required. -/
theorem cancel_taps {D : Type} {P : D → Type} (μ : ∀ d, Mean (P d)) (ν : Mean D)
    (f : ∀ d, P d → ℝ) (z base : D → ℝ) :
    ν (fun d => z d + base d) - ν (fun d => μ d (fun p => f d p + base d)) =
      ν z - ν (fun d => μ d (f d)) := by
  have eq : (fun d => μ d (fun p => f d p + base d)) =
      (fun d => μ d (f d) + base d) := by
    funext d
    rw [Mean.add,(μ d).const]
  rw [eq,Mean.add,Mean.add]
  ring

/-- Compare once over the systems, then over the dilations. No single
ceiling over all the finite tables or all populations is needed. -/
theorem two_means {D : Type} {P : D → Type} (μ : ∀ d, Mean (P d)) (ν : Mean D)
    (f g : ∀ d, P d → ℝ) (z' : D → ℝ) (k : ℝ)
    (h : ∀ d p, 0 ≤ f d p ∧ 0 ≤ g d p ∧ f d p ≤ g d p + k)
    (dom : ∀ d, Dominated (μ d) (g d) (z' d)) (hz : Mean.Bdd z') :
    Mean.Bdd (fun d => μ d (f d)) ∧
    ν (fun d => μ d (f d)) ≤ ν z' + k := by
  have step := fun d => population (μ d) (f d) (g d) (z' d) k (fun p => (h d p).1)
    (fun p => (h d p).2.1) (fun p => (h d p).2.2) (dom d)
  obtain ⟨r,hr⟩ := id hz
  have b := Mean.Bdd.of_interval (fun d => (step d).2.1)
    (fun d => (step d).2.2.trans (add_le_add_left (abs_le.mp (hr d)).2 k))
  have v := (restrictMean ν).mono b (ZeroScale.bdd_shift hz k) (fun d => (step d).2.2)
  change ν _ ≤ ν (fun d => z' d + k) at v
  rw [Mean.add,ν.const] at v
  exact ⟨b,v⟩


end
end Erdos366.ReturnGate
