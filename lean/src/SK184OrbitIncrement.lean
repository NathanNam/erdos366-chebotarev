import SK184OrbitLower
import SK184TileDecouple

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

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K}

/-- Orbit variant of NeutralSubstitution.increment. The same
threshold works for every choice of finite covers, with different
index types and bands permitted for different conjugates. -/
theorem orbitIncrement184 [Profiles] [IsGalois ℚ K]
    (P : System K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 →
      R ≤ Real.log v.resPrime.val →
      ∀ {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)] {D : ∀ σ, ι σ → Band},
      (∀ σ, CoversOrbit184 v.resPrime (Nat.card (Gal(K/ℚ))) (D σ)) →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows184 c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / Real.log v.resPrime.val := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N,fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (Real.log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * Real.log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile184 c.J t D v.resPrime.val) := orbitLower184 P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile184 c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / Real.log v.resPrime.val) by linarith only [lo,this]
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (tileDecouple184 c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orbitIncrement184
