import X68Quotient
import X68Shift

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
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)
variable (t : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G))
variable (ht : Valued.v (algebraMap (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G))
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)) t) = WithZero.exp (-1 : ℤ))
local notation "W" => LocalAlphabet G t (eW * L)
local notation "πL" => localProject G (le_refl (eW * L)) t ht

variable [Finite (LocalAlphabet G t (FinPlace.e (Tile.place G) * L))]
include ht

theorem bounds (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hn : 1 ≤ n)
    (hl : j+n-1 ≤ L) (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f)
    (Q : (ℝ → ℝ) → BProbe Z.series I (fun _ => W))
    (hQ : ∀ g, Admissible b (top v.resPrime n L m) g →
      ((Q g).pull (fun _ => (πL).toAddMonoidHom)).raw = lit g)
    (hj : 1 ≤ j) (x : A) (hx : x ≠ 0) :
    Q (trim (localHeight G x + (j-1:ℝ) * digit G) f) ≤
      (Q f).pull (fun _ => AddMonoidHom.mulLeft (Ideal.Quotient.mk _ x)) ∧
    (Q f).pull (fun _ => AddMonoidHom.mulLeft (Ideal.Quotient.mk _ x)) ≤
      Q (trim (max 0 (localHeight G x - (j-1:ℝ) * digit G)) f) := by
  obtain ⟨ℓ,hx'⟩ := order_exists G x hx
  obtain ⟨hd,hu⟩ := amounts G hj hx'
  obtain ⟨y,hy,hy'⟩ := exact_lift G t ht L x hx'
  obtain ⟨P,_,he,_,hp⟩ := on_ring Z I G hκ hm hL hn hl hb hf
  have he' : P = (Q f).pull (fun _ => (πL).toAddMonoidHom) :=
    BProbe.raw_injective (he.trans (hQ f hf).symm)
  have hc (d : ℕ) := hQ _ (trim_admissible hf
    (mul_nonneg (Nat.cast_nonneg d) (digit_pos G).le))
  have hbnd := hp ℓ y hj hy
  rw [he',commute,hy'] at hbnd
  rw [hd,hu]
  constructor
  · apply (BProbe.pull_le_iff (fun _ => (πL).toAddMonoidHom)
      (Eventually.of_forall fun _ => onto_factor G t ht L)).mp
    rw [← BProbe.raw_le,hc]
    exact hbnd.1
  · apply (BProbe.pull_le_iff (fun _ => (πL).toAddMonoidHom)
      (Eventually.of_forall fun _ => onto_factor G t ht L)).mp
    rw [← BProbe.raw_le,hc]
    exact hbnd.2

end
end Erdos366.Scale
