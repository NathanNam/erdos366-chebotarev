import Z19Step
import Y19Source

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

/-- Read the coordinates of the literal flag separately. -/
def flagRead (Z : ScaledModel v κ) (I : Sector) (L d : ℕ)
    (M : Matrix (Fin m) (Fin m) (𝓞 E)) (b : Plane) (f : Fin m → ℝ → ℝ) :=
  (Probe.pi (fun j => ((unshifted Z E L d I (f j)).shift b).pull b
    (overLit Z E L))).pull b (fun _ => flagO E (p^L) M)

omit [IsGalois ℚ E] in
theorem flag_step (M : Matrix (Fin m) (Fin m) (𝓞 E)) (b : Plane)
    {x : Tilt v.resPrime} (t : Fin m → Tilt v.resPrime)
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ j, nu v.resPrime (t j) ≤ nu v.resPrime x) :
    flagRead Z I (l+1) d M b (fun j => Columns.level s (nu v.resPrime (t j))) =
      modFlag B I M t he hle b := by
  let f := fun _ : Z.ι => flagO E (p^(l+1)) M
  let P := fun j => (multi Z E (low B I t he hle j)).raw.shift b
  let Y := fun _ : Z.ι => Fin m → ModO E (p^(l+1))
  have h (W : World Z.series) (y : W.Val Y) :
      W.Has ((Probe.pi (fun j => (P j).pull b (overLit Z E (l+1)))).pull b f) y ↔
      W.Has (((Probe.pi P).pull b (literalVec Z E (l+1) m)).pull b f) y := by
    rw [World.has_pull,World.has_pull,World.has_pi,World.has_pull]
    refine and_congr_right fun hy => ?_
    rw [and_iff_right (BProbe.tap_map hy (fun i z => f i z)),World.has_pi]
    refine forall_congr' fun j => ?_
    rw [World.has_pull,and_iff_right (BProbe.tap_map hy (fun i z => f i z j))]
    rfl
  exact le_antisymm (Probe.le_iff.mpr fun W y => (h W y).mpr)
    (Probe.le_iff.mpr fun W y => (h W y).mp)

end
end Erdos366.Aligned
