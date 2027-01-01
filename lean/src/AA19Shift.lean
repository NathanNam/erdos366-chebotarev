import AA19Partition
import Z19Source

namespace Erdos366.Cells
noncomputable section
open Erdos366.Aligned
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
    {Z : ScaledModel v κ} {l d m k n J : ℕ} (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {α : Type} {s : α → Set ℝ} (B : ∀ i, Frame Z (l+1) d (s i))
    {ι : α → Type} [∀ i, Fintype (ι i)] (e : E →+* ℂ_[v.resPrime])
    (σ : ∀ i, ι i → E ≃ₐ[ℚ] E) (r : ∀ i, ι i → ℤ) (q : ∀ i, ι i → ℕ)
    (P : ℕ) (A : ∀ i, ι i → Fin m → 𝓞 E) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : α → Fin m → Tilt v.resPrime) (x : α → Tilt v.resPrime)
local notation "p" => v.resPrime.val
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

include B in
/-- Spectral 7980–8069 at the step stage. The left side uses one common root
for the arithmetic jets on their original dilated bands. The occurrence
indices need not be independent, and the list can visit them repeatedly. -/
theorem shifted_increment_mod (S : Finset α)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i) (s j))
    (hi : Inside v.resPrime.val (⋃ i ∈ S, s i))
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i j, t i j ≠ 0)
    (he : ∀ i, nu v.resPrime (x i) ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ i j, nu v.resPrime (t i j) ≤ nu v.resPrime (x i))
    (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ l+1)
    (hk : l+1 < k) (hk' : (n:ℝ) ≤ (p:ℝ)^(k-(l+1)))
    (hj : ∀ i z, q i z ≤ J) (hr : ∀ i z, (l:ℤ)+1 < (d:ℤ)+r i z)
    (hX : ∀ i z, (p:ℝ)^(r i z) * nu v.resPrime (x i) ≤ (n:ℝ)*Real.log p)
    (a : ℝ) (rows : ∀ i, List (ι i)) (hv : ∀ i z, z ∈ rows i) :
    let G := fun i => flagRead Z I (l+1) d M (up a)
      (fun j => Columns.level (s i) (nu v.resPrime (t i j)))
    let R := fun i => rowRead Z I (l+1) k e (σ i) (q i) (A i) a
      (fun z => shifted v.resPrime (r i z) (s i) (nu v.resPrime (x i))) (rows i)
    (stack (up a) S G ⊔ (stack (up a) S R).pull (up a) (times Y P)).cap (up a) -
        (stack (up a) S G).cap (up a) =
      BProbe.scale Z.U I (∑ i ∈ S,
        (nu v.resPrime (x i) * ∑ z, (q i z : ℝ) -
          finiteCost (slots v e (σ i) (r i)) (q i) P (rowsOver v.resPrime (A i)) F
            (t i) (x i)) * width (s i)) := by
  intro G R
  let τ := fun i => slots v e (σ i) (r i)
  have hL : ∀ i, enough (τ i) (q i) (x i) (l+1) := fun i =>
    common_precision (τ i) (q i) (hj i) (fun z _ => hX i z) hl _ le_rfl
  have eG : G = fun i => modFlag (B i) I M (t i) (he i) (hle i) (up a) :=
    funext fun i => flag_step (B i) I M (up a) (t i) (he i) (hle i)
  have eR : R = fun i => modList (B i) I (τ i) (q i) (A i) (he i) (up a) (rows i) :=
    funext fun i => list_step (B i) I e (σ i) (r i) (q i) (A i) a (rows i)
      (he i) hJ hn hl hk hk' (hj i) (hr i) (hX i)
  rw [eG,eR]
  exact partition_increment_mod I B τ q P A M F t x he hle S hd hi hM hx ht hL (up a) rows hv

end
end Erdos366.Cells
