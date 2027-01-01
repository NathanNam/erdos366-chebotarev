import X68Global
import X68Lift
import X68Descend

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

omit [IsGalois ℚ E] in
theorem onto_factor (L : ℕ) : Function.Surjective (localProject G (le_refl (eW * L)) t ht) :=
  (localEquiv (Tile.place G) t ht _).surjective.comp (project_onto G _)

theorem factor_family (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hn : 1 ≤ n)
    (hl : j+n-1 ≤ L) (hb : IsBand b) :
    letI := finite_local G t ht (eW*L)
    ∃ Q : (ℝ → ℝ) → BProbe Z.series I (fun _ => W),
      ∀ g, Admissible b (top v.resPrime n L m) g →
        ((Q g).pull (fun _ => (πL).toAddMonoidHom)).raw = lit g := by
  have := finite_local G t ht (eW*L)
  suffices ∀ g, Admissible b (top v.resPrime n L m) g →
      ∃ P : BProbe Z.series I (fun _ => W),
        (P.pull (fun _ => (πL).toAddMonoidHom)).raw = lit g by
    choose! Q hQ using this
    exact ⟨Q,hQ⟩
  intro g hg
  obtain ⟨P,_,he,hk,_⟩ := on_ring Z I G hκ hm hL hn hl hb hg
  obtain ⟨Q,hQ⟩ := Scale.descend πL (onto_factor G t ht L) P (by
    intro Ω x hx hx0
    refine hk Ω x hx (fun i w => (localEquiv (Tile.place G) t ht _).injective ?_)
    rw [map_zero]
    exact hx0 i w)
  exact ⟨Q,(congrArg BProbe.raw hQ).trans he⟩

end
end Erdos366.Scale
