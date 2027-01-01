import P18Rows
import P18Exact
import P18Scale
import PivotAttain

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
open Global366.SymStep
variable [IsGalois ℚ E] (τ : ι → Slot p E)
    (L : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))

def filtered (k : ι → ℕ) (r : ℝ) : Prop :=
  RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
    (Coker (parameter τ) L k) r

def mass (k : ι → ℕ) : ℝ :=
  RLength (prism p) (algebraMap (prism p).A ((prism p).R E)) (Coker (parameter τ) L k)

def colength (k : ι → ℕ) : ℝ := mass τ L k * Real.log p.val

theorem measured (k : ι → ℕ) (r : ℝ) (hr : filtered τ L k r) : mass τ L k = r :=
  RSize.eq_length _ _ (rrefined_sized (prism p)
    (algebraMap (prism p).A ((prism p).R E)) (M := Coker (parameter τ) L k) hr)

theorem initial : filtered τ L 0 0 := by
  let M := Coker (parameter τ) L (0 : ι → ℕ)
  have h (x : M) : x = 0 := by
    obtain ⟨v,rfl⟩ := (LinearMap.range (requests (parameter τ) L 0)).mkQ_surjective x
    have hv : v = 0 := by
      funext i
      obtain ⟨a,ha⟩ := mk_surj (parameter τ i) 0 (v i)
      change v i = 0
      rw [← ha,mk_zero_iff,pow_zero]
      exact one_dvd _
    rw [hv,map_zero]
  let _ : Subsingleton M := ⟨fun x y => (h x).trans (h y).symm⟩
  let _ : Module (prism p).A M := Module.compHom M
    (algebraMap (prism p).A ((prism p).R E))
  exact Refined.zero M

variable [DecidableEq ι]

theorem splice (k : ι → ℕ) (i : ι) (z : OC p) (hz : z ≠ 0)
    (he : ∀ a, a ∈ readings (parameter τ) (direction τ) L k i ↔ z ∣ a)
    {r : ℝ} (hr : filtered τ L k r) :
    filtered τ L (bump k i) (1 / (p.val:ℝ)^(τ i).1 * ord p z + r) := by
  let _ : Module ((prism p).R E) (OC p ⧸ Ideal.span ({z} : Set (OC p))) :=
    Module.compHom _ (direction τ i)
  obtain ⟨j,hj,hker,hs⟩ := exact_sequence _ _ (regular τ) (vanishes τ) (onto τ) L k i z he
  exact rrefined_exact (prism p) (algebraMap (prism p).A ((prism p).R E))
    j (discard (parameter τ) L k i) hj hker hs (scaled_layer τ i z hz) hr

theorem measured_all [Fintype ι]
    (hp : ∀ k i, PrincipalRead (parameter τ) (direction τ) L k i) (k : ι → ℕ) :
    filtered τ L k (mass τ L k) := by
  have claim (l : ι → ℕ) : ∃ r, filtered τ L l r := by
    refine counts_induct (fun j => ∃ r, filtered τ L j r) ⟨0,initial τ L⟩ ?_ l
    rintro j i ⟨r,hr⟩
    obtain ⟨z,hz,he⟩ := hp j i
    exact ⟨_,splice τ L j i z hz he hr⟩
  obtain ⟨r,hr⟩ := claim k
  rwa [measured τ L k r hr]

theorem increment [Fintype ι]
    (hp : ∀ k i, PrincipalRead (parameter τ) (direction τ) L k i)
    (k : ι → ℕ) (i : ι) (z : OC p) (hz : z ≠ 0)
    (he : ∀ a, a ∈ readings (parameter τ) (direction τ) L k i ↔ z ∣ a) :
    colength τ L (bump k i) = colength τ L k +
      (p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(z : ℂ_[p])‖) := by
  have h := splice τ L k i z hz he (measured_all τ L hp k)
  unfold colength
  rw [measured _ _ _ _ h, add_mul, add_comm, mul_assoc, ord_units, one_div, zpow_neg]

end
end Erdos366.Layer
