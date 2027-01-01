import X68Bounds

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

include ht

theorem all_shifts (a : ℝ) (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hn : 1 ≤ n)
    (hl : j+n-1 ≤ L) (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    letI := finite_local G t ht (eW * L)
    let jet := literalJet Z I L m (monomial v.resPrime G j) (up a)
    (∀ y : ModO E (p^L), (jet f).pull (up a) (fun _ => AddMonoidHom.mulLeft y) ≤ jet f) ∧
    (Ideal.span ({t^(eW*L)} : Set A) = Ideal.span ({(p : A)^L} : Set A)) ∧
    ∃ D : (ℝ → ℝ) → Probe Z.series I (fun _ => W),
      (∀ g, Admissible b (top v.resPrime n L m) g →
        (D g).pull (up a) (fun _ => (πL).toAddMonoidHom) = jet g) ∧
      (∀ y : W, IsUnit y → (D f).pull (up a) (fun _ => AddMonoidHom.mulLeft y) = D f) ∧
      (1 ≤ j → ∀ x : A, x ≠ 0 →
        D (trim (localHeight G x + (j-1:ℝ) * digit G) f) ≤
          (D f).pull (up a) (fun _ => AddMonoidHom.mulLeft (Ideal.Quotient.mk _ x)) ∧
        (D f).pull (up a) (fun _ => AddMonoidHom.mulLeft (Ideal.Quotient.mk _ x)) ≤
          D (trim (max 0 (localHeight G x - (j-1:ℝ) * digit G)) f)) := by
  have := finite_local G t ht (eW * L)
  dsimp only
  obtain ⟨Q,hQ⟩ := factor_family Z I G t ht hκ hm hL hn hl hb
  obtain ⟨P,hs,he,_,_⟩ := on_ring Z I G hκ hm hL hn hl hb hf
  have he' : (Q f).pull (fun _ => (πL).toAddMonoidHom) = P :=
    BProbe.raw_injective ((hQ f hf).trans he.symm)
  refine ⟨?_,prime_ideal G t ht L,fun g => (Q g).raw.shift (up a),?_,?_,?_⟩
  · intro y
    rw [base_shift,← he,pull_shift_zero,Probe.shift_le_shift_iff]
    exact BProbe.raw_mono (hs (fun _ => y))
  · intro g hg
    rw [base_shift,pull_shift_zero,← BProbe.raw_pull,hQ g hg]
  · intro y hy
    rw [pull_shift_zero,← BProbe.raw_pull,unit_eq _ (onto_factor G t ht L)
      (show ((Q f).pull (fun _ => (πL).toAddMonoidHom)).Stable by rw [he']; exact hs) y hy]
  · intro hj x hx
    have h := bounds Z I G t ht hκ hm hL hn hl hb hf Q hQ hj x hx
    rw [pull_shift_zero,← BProbe.raw_pull,Probe.shift_le_shift_iff,Probe.shift_le_shift_iff]
    exact ⟨BProbe.raw_mono h.1,BProbe.raw_mono h.2⟩

end
end Erdos366.Scale
