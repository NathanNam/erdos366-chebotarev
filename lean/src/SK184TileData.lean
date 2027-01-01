import OAI.NumberTheory.Beal.NeutralSubstitution.Tile
import OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.SectorTap.Tile
import OAI.NumberTheory.Beal.JetBounds.Lower
import OAI.NumberTheory.Beal.WindowPrice.Transfer

namespace Erdos366.Skeleton.Neutral
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8200

variable {K : Type} [Field K] [NumberField K]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)]
  {I : Sector} {t : ℝ} {D : ∀ σ, ι σ → Band}

abbrev tileRep184 {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)

/-- All labels read the same residue variable. Each has its own
finite family of bands. -/
def tile184 (I : Sector) (t : ℝ) (D : ∀ σ, ι σ → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i : ι σ, Test.win
    (.marker I (fun x => σ • tileRep184 x) Env.typed_atom) (D σ i) t

theorem seesTile184 {n : ℕ} [NeZero n] {W : World L.series}
    {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile184 I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i : ι σ,
      L.RealizesProfile W (.full I) ((D σ i).up 0 t)
        (σ • (fun j ω => tileRep184 (x j ω))) := by
  simp only [tile184, Test.read_sum, World.sees_finset_sup, ha, true_and,
    Finset.mem_univ, forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- A common tap seen on the cover chosen separately for each conjugate. -/
def HasWindows184 (c : Cut) (L : ScaledModel v κ) (D : ∀ σ, ι σ → Band)
    (t : ℝ) (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x →
    ∀ (σ : Gal(K/ℚ)) (i : ι σ),
      L.RealizesProfile W c ((D σ i).up 0 t) (σ • (fun j ω => f (x j ω)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileRep184
#print axioms Erdos366.Skeleton.Neutral.tile184
#print axioms Erdos366.Skeleton.Neutral.seesTile184
#print axioms Erdos366.Skeleton.Neutral.HasWindows184
