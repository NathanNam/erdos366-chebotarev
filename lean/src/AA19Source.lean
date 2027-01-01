import AA19Recombine
import AA19Profile

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {l d m : ℕ} (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (A : Family v.resPrime β) (c : ℝ → γ) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ) (a : β → Fin m → 𝓞 E)
    (P : ℕ) (M : Matrix (Fin m) (Fin m) (𝓞 E)) (F : Coordinates v.resPrime E m)
    (t : Cell A true γ → Fin m → Tilt v.resPrime) (x : Cell A true γ → Tilt v.resPrime)
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

/-- Step energy stage of Spectral 7980–8077, for original labels and
arbitrary finite measurable refinements. Simultaneous rows may be dependent. -/
theorem original_increment (b : ℝ) (U : List β) (hU : ∀ j, j ∈ U)
    (hc : ∀ y, MeasurableSet {u | c u = y}) (hκ : 0 < κ)
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    {X : ℝ} (hr : Ready A q X (l+1) d)
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i j, t i j ≠ 0)
    (he : ∀ i, nu v.resPrime (x i) ≤ X)
    (hle : ∀ i j, nu v.resPrime (t i j) ≤ nu v.resPrime (x i)) :
    sectorGain Z I (l+1) d e g q a P M b U
      (fun j => onBase A c fun i => nu v.resPrime (t i j))
      (fromPieces A c fun i => nu v.resPrime (x i)) =
    BProbe.scale Z.U I (totalStep A c (tag (v := v) e g) q a P F t x) := by
  obtain ⟨hd,hX,J,n,hJ,hn,hl,hk,hq,hs⟩ := hr
  have : Nonempty γ := ⟨c 1⟩
  have B : ∀ i : Cell A true γ, Frame Z (l+1) d (piece c i) :=
    fun i => ⟨hκ,hd,band_piece hc i⟩
  exact recombined_increment_mod (ι := fun i : Cell A true γ => ↥i.val)
    I e g q a Finset.univ label (fiber A true γ) U (fun i => Finset.univ.toList)
    P M F t x B (fun _ z => z.val.1)
    (some_cell A c) (incidence A true) (inhabited_fiber A) hU
    (fun i z => Finset.mem_toList.mpr (Finset.mem_univ z))
    (fun _ _ _ _ h => disjoint_pieces c h) (whole_inside A c) hM hx ht
    (fun i => ⟨height_nonneg _ _,(he i).trans hX⟩) hle hJ hn hl hd hk hq
    (fun i z => (hs γ i z).1) (fun i z => (hs γ i z).2 _ (he i)) b

end
end Erdos366.Cells
