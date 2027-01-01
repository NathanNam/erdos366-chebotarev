import R18Depth
import R18Signed
import X19ModRead

namespace Erdos366.Bands
open Erdos366.Flag Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ} [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (q : ι → ℕ)

variable (P : ℕ) (a : ι → Fin m → (prism p).R E)
    (F : Coordinates p E m) (u : Fin m → Tilt p) (x : Tilt p)

theorem row_times :
    (P : (prism p).R E) • requests (parameter τ) (corrected a F u) q =
    requests (parameter τ) (corrected (fun i j => (P : (prism p).R E) * a i j) F u) q := by
  apply LinearMap.ext
  intro c
  rw [LinearMap.smul_apply,requests,requests,LinearMap.comp_apply,LinearMap.comp_apply,← map_smul]
  apply congrArg
  funext i
  let y := F (taps (fun j => cutoff p ((prism p).R E) (u j)) c)
  change (P : (prism p).R E) * ∑ j, a i j * y j =
    ∑ j, (P : (prism p).R E) * a i j * y j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

variable [Fintype ι] [DecidableEq ι]

def addCost : ℝ := (-Real.log ‖(P:ℂ_[p])‖) * ∑ i, (p.val:ℝ)^(-(τ i).1) * (q i:ℝ)

omit [NumberField E] [IsGalois ℚ E] [DecidableEq ι] in
theorem factor_charge : (∑ i, Erdos366.Flag.charge τ q i (P:E)) = addCost τ q P := by
  unfold addCost Erdos366.Flag.charge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_natCast]
  ring

/-- At a single frequency and value-group energies, the non-strict
threshold suffices. This says nothing about the capacity formula for
dependent rows or the uniform integrated result. -/
theorem stable_at (b : ι → Fin m → E) (hb : Independent τ b)
    (ha : ∀ i k, Represents p (b i k) (a i k))
    (hP : 0 < P) (hu : ∀ j, u j ≠ 0) (hx : x ≠ 0)
    (h0 : volume τ q F (fun _ => 1) b + addCost τ q P ≤ nu p x)
    (hd : ∀ j, volume τ q F (fun _ => 1) b + addCost τ q P + nu p (u j) ≤ nu p x) :
    finiteCost τ q P a F u x = volume τ q F u b + addCost τ q P := by
  have hp : (P:E) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  let c := fun i => (P:E) • b i
  let A := fun i j => (P : (prism p).R E) * a i j
  have hc : Independent τ c := fun i => (hb i).units_smul (fun _ => Units.mk0 (P:E) hp)
  have hA (i j) : Represents p (c i j) (A i j) := by
    have h := (ha i j).mul_const (P : 𝓞 E)
    rw [map_natCast,show ((P : 𝓞 E) : E) = (P:E) by exact map_natCast (algebraMap (𝓞 E) E) P,
      mul_comm (b i j),mul_comm (a i j)] at h
    exact h
  have hs (v : Fin m → Tilt p) (hv : ∀ j, v j ≠ 0) :
      volume τ q F v c = volume τ q F v b + addCost τ q P := by
    rw [← factor_charge]
    exact diagonal_change τ q F v hv b hb (fun _ => (P:E)) (fun _ => hp)
  rw [← hs (fun _ => 1) (fun _ => one_ne_zero)] at h0 hd
  have h := depth τ q c hc A hA F u hu x hx h0 hd
  have e : factorImage (requests (parameter τ) (corrected a F u) q) P
      (cutoff p ((prism p).R E) x) = LinearMap.range (requests (parameter τ) (corrected A F u) q) := by
    unfold factorImage
    rw [row_times]
    apply sup_eq_left.mpr
    rintro _ ⟨y,rfl⟩
    exact h y
  rw [← hs u hu,integral_volume τ q F u hu c hc A hA]
  unfold finiteCost factorQuot colength mass Coker
  rw [e]
end
end Erdos366.Bands
