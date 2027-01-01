import H68Sector
import H68Floor
import S14Merge

namespace Erdos366.Raise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

variable (Z) (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable {x y a T₀ θ : ℝ}

theorem merge_all (a : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j ≤ J) (hl : J+n-1 ≤ L) (hm : L < m) (hb : IsBand b)
    {δ : Type*} (D : Finset δ) (F : δ → ℝ → ℝ)
    (hF : ∀ i ∈ D, Admissible b (top v.resPrime n L m) (F i)) :
    arithmetic Z I ι σ a j L m (high D F) =
      stack (up a) D fun i => arithmetic Z I ι σ a j L m (F i) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simp only [Sep.high,Sep.stack,dite_eq_right Finset.not_nonempty_empty]
    have hu := Tile.upper Z I ι σ a j l.succ m hκ (Window.const 0) le_rfl
      (Eventually.of_forall fun _ => le_rfl)
    rw [add_zero] at hu
    exact le_antisymm hu (Probe.tap_le_pull _ _ _)
  · exact merge Z I ι σ a hκ hJ hn hj hl hm hb hd hF

/-- Single-profile assertions of Theorem 6.8(i) in one statement.
No assumption of simplicity for p is made. -/
theorem profiles (a : ℝ) (w : PPlace E v.resPrime)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ L) (hm : L < m) (hb : IsBand b)
    (hf : Admissible b (top v.resPrime n L m) f) :
    let P := arithmetic Z I ι σ a j L m f
    let C := BProbe.scale Z.U I (j * ∫ z in b, f z ∂logHaar)
    (j = 0 → P = Probe.tap (up a)) ∧
    (∀ k, j ≤ k → k ≤ J → P ≤ arithmetic Z I ι σ a k L m f) ∧
    P ≤ Probe.tap (up (essSup (fun z => a + f z) logHaar)) ∧
    (∀ S, S ≤ I → P.res S = arithmetic Z S ι σ a j L m f) ∧
    (∀ s, arithmetic Z I ι σ (a+s) j L m f = P.shift (up s)) ∧
    (∀ t, a ≤ t → P ⊔ Probe.tap (up t) = arithmetic Z I ι σ t j L m (lowered (t-a) f)) ∧
    P.cap (up a) ≤ C ∧ (SimpleBand ((p:ℝ)^w.val.f) b → P.cap (up a) = C) := by
  have hp := profile_laws Z I ι σ a hκ hJ hn hj hl hm hb hf.1 hf.2.1 hf.2.2
  refine ⟨hp.1.2.2,?_,upper_essSup Z I ι σ a j L m hκ hf.1,
    fun _ h => restrict_sector Z I ι σ a h hκ hm hn (by omega) (by omega) hb hf,
    fun s => Rho.translated Z I ι σ a s _ _ _ _,
    fun _ h => raise_floor Z I ι σ h hκ hm hn (by omega) (by omega) hb hf,
    hp.1.1, fun hi => single Z I ι σ w a hκ hJ hn hl hm hj hb hi hf.1 hf.2.1 hf.2.2⟩
  intro k hk hk'
  cases L with
  | zero => omega
  | succ l =>
    exact literal_mono Z I _ _ hκ hm hn hk hb hf.1 hf.2.1 hf.2.2

end
end Erdos366.Raise
