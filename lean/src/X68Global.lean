import X68Prepare
import X68Alg

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable (Z) (I : Sector) [IsGalois ℚ E] (G : Fontaine.Branch v.resPrime E)
local notation "eW" => FinPlace.e (Tile.place G)
local notation "stepW" => Real.log v.resPrime.val / FinPlace.e (Tile.place G)
local notation "lit" => baseJet Z I L m (monomial v.resPrime G j)
local notation "π₀" => project G (le_refl (eW * L))

/-- Exact order on the literal ring, before passage to the completed quotient. -/
theorem on_ring (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hn : 1 ≤ n)
    (hl : j+n-1 ≤ L) (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    ∃ Q : BProbe Z.series I (fun _ => ModO E (p^L)), Q.Stable ∧ Q.raw = lit f ∧
      (∀ (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (p^L))),
        Ω.Has (Probe.tap 0 : Probe Z.series I _) x →
        (∀ i w, π₀ (x i w) = 0) → Ω.Has Q.raw x) ∧
      ∀ (ℓ : ℕ) (y : 𝓞 E), 1 ≤ j → ‖G y‖ = radius G ^ ℓ →
        lit (trim (((ℓ+j-1 : ℕ):ℝ) * stepW) f) ≤
          (Q.pull (fun _ => AddMonoidHom.mulLeft (modO (p^L) y))).raw ∧
        (Q.pull (fun _ => AddMonoidHom.mulLeft (modO (p^L) y))).raw ≤
          lit (trim (((ℓ+1-j : ℕ):ℝ) * stepW) f) := by
  obtain ⟨P,hs,ht,hq,hpull⟩ := prepared Z I G hκ hm hL hn hl hb hf
  refine ⟨P.pull (overLit Z E L),hs.pull (fun i => Over.literal (t_cast Z L i)),hq,?_,?_⟩
  · refine free_kernel Z I G P m (le_refl (eW * L)) ?_
    intro y hy
    exact le_bot_iff.mp ((pair_le (action Z E L m) hs ht (Scale.kernel G j y hy)).trans_eq
      (precision Z P m))
  intro ℓ y hj hy
  obtain ⟨z,hz,hν,hr⟩ := attained G
  obtain ⟨h₁,h₂⟩ := sandwich G hr y hy hj
  rw [literal_mul Z P m y,← hν,← hpull z (ℓ+j-1) hz,← hpull z (ℓ+1-j) hz]
  exact ⟨BProbe.raw_mono (BProbe.pull_mono _ (pair_le _ hs ht h₁)),
    BProbe.raw_mono (BProbe.pull_mono _ (pair_le _ hs ht h₂))⟩

end
end Erdos366.Scale
