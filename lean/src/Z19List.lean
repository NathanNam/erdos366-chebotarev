import Z19Arithmetic
import Y19Source
import W19Uniform

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val
variable {ι : Type}
    (e : E →+* ℂ_[v.resPrime]) (σ : ι → E ≃ₐ[ℚ] E) (r : ι → ℤ)
    (q : ι → ℕ) (A : ι → Fin m → 𝓞 E)

def slots (v : FinPlace K) (e : E →+* ℂ_[v.resPrime]) (σ : ι → E ≃ₐ[ℚ] E)
    (r : ι → ℤ) (i : ι) : Layer.Slot v.resPrime E :=
  (r i,branchOf (v := v) e (σ i))

/-- Independent of the aligned frame, its root, and all representatives in the tilt. -/
def rowRead (Z : ScaledModel v κ) (I : Sector) (L k : ℕ)
    (e : E →+* ℂ_[v.resPrime]) (σ : ι → E ≃ₐ[ℚ] E) (q : ι → ℕ)
    (A : ι → Fin m → 𝓞 E) (a : ℝ) (f : ι → ℝ → ℝ) (rows : List ι) :=
  rows.foldr (fun i R => R ⊔ (arithmetic Z I e (σ i) a (q i) L k (f i)).pull (up a)
    (fun _ => rowO E (p^L) (A i))) (Probe.tap (up a))

theorem list_step (a : ℝ) (rows : List ι)
    {x : Tilt v.resPrime} (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1)
    (hk : l+1 < k) (hk' : (n:ℝ) ≤ (p:ℝ)^(k-(l+1)))
    (hj : ∀ i, q i ≤ J) (hd : ∀ i, (l:ℤ)+1 < (d:ℤ)+r i)
    (hX : ∀ i, (p:ℝ)^(r i) * nu v.resPrime x ≤ (n:ℝ)*Real.log p) :
    rowRead Z I (l+1) k e σ q A a
        (fun i => shifted v.resPrime (r i) s (nu v.resPrime x)) rows =
      modList B I (slots v e σ r) q A he (up a) rows := by
  exact congrArg (fun R : ι → Probe Z.series I
      (fun _ => ModO E (p^(l+1))) =>
        rows.foldr (fun i Q => Q ⊔ (R i).pull (up a)
          (fun _ => rowO E (p^(l+1)) (A i))) (Probe.tap (up a)))
    (funext fun i => shifted_step B I e (σ i) a (r i) (q i) he hJ hn hl hk hk'
      (hj i) (hd i) (hX i))

end
end Erdos366.Aligned
