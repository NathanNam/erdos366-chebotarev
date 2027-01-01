import CA77Focus
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}

/-- The coordinate readings of an element of the reduced extension algebra. -/
def JetsAt (Z : ScaledModel v κ) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (hd : 0 < d) (δ : ModO E (p^L)) (Ω : World Z.series) (I : Sector)
    (j m : ℕ) (f : ℝ → ℝ) (x : Ω.Val (fun _ => Extension d δ)) :=
  ∀ k, Ω.Has (arithmetic Z I ι σ 0 j L m f) (readAt Ω hd δ k x)

/-- Full vector form of the fork, for every output fragment across the
parent sector. Both input orders may vanish. -/
theorem all_coordinates {I₁ I₂ : Sector} {C : Cut} {j₁ j₂ : ℕ}
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j₁+j₂ ≤ J) (hL : J+n-1 ≤ L) (hm : L < m)
    (h₁ : I₁ ≤ C.I) (h₂ : I₂ ≤ C.I) (h : Erdos366.Nested.Shares I₁ I₂ C.J)
    {a b H : ℝ} (ha : 0 < a) (hab : a ≤ b) (hH : 0 ≤ H)
    (bound : b*H ≤ top v.resPrime n L m)
    {hd : 0 < d} {δ : ModO E (p^L)} [Finite (Extension d δ)]
    {Ω : World Z.series} {x y z : Ω.Val (fun _ => Extension d δ)}
    (hx : JetsAt Z ι σ hd δ Ω I₁ j₁ m (rise 0 H (lowerChild I₁ C.J I₂ a b)) x)
    (hy : JetsAt Z ι σ hd δ Ω I₂ j₂ m (rise 0 H (upperChild I₁ C.J I₂ a b)) y)
    (fr : Fragment Ω C.I C.J (x*y) z) :
    JetsAt Z ι σ hd δ Ω C.J (j₁+j₂) m (rise 0 (H/3) (Icc a b)) z := by
  have band := isBand_Icc ha b
  have sub : Icc a b ⊆ Iic b := fun _ hz => hz.2
  have fit := within_top band sub (by positivity : 0 ≤ H/3)
    (show b*(H/3) ≤ top v.resPrime n L m from
      (mul_le_mul_of_nonneg_left (by linarith : H/3 ≤ H) (ha.le.trans hab)).trans bound)
  obtain ⟨_,_,closure,_⟩ := (theorem_6_8.{0,0} Z).scalars C.J ι σ 0 hκ hJ hn hj hL hm band fit
  have high := upper_essSup Z C.J ι σ 0 (j₁+j₂) L m hκ fit.1
  intro k
  refine fragment_jet C.le (Probe.tap_le_pull _ _ _) high ?_
    (map_fragment C.le (fun _ => coeff hd δ k) fr)
  refine assemble C.le hd δ closure ?_ k
  intro i j
  exact (one_product Z ι σ hκ hJ hn hj hL hm h₁ h₂ h ha hab hH bound Ω _ _ (hx i) (hy j)).1

end
end Erdos366.CoordinateGate
