import SK178Range
import SK178Depth

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)
  (p : Nat.Primes) (v : PPlace E p.val)
  (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G)

/-- The ordered clause chooses its precision threshold after the residual
heights and the root threshold after precision. Both can be chosen before
the model. Only the positive meet estimate remains here. -/
theorem actual178 (hp : p ∈ b.pr) (hc : calibrated d b U sys q)
    (k : ℕ) (hk : 0 < k)
    (hmeet : ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      ∃ (C : ℕ) (R : ℕ → ℕ),
        ∀ (u : ℕ) [NeZero u] [NeZero (modulus b.pr l * u)]
          (h : modulus b.pr (l+k) ∣ modulus b.pr l * u)
          (F : JetRange (G := G) d p v (modulus b.pr l * u)),
          C ≤ F.prec → R F.prec ≤ F.root →
          Erdos366.BlockFlag.exponent v.val.resPrime u = F.prec →
          v.val.resPrime.val ^ k ∣ u →
          ∀ Z : ScaledModel v.val (q G).κ₀,
            meetLower d b t U p v (q G) l k Z _ hp h
              (rowParts d b t U p v (q G) Z _ (fullJets d p v (q G) Z _ F))) :
    rowTail d b t U p v q hp := by
  refine ⟨k,hk,?_⟩
  have hg := hc.2.1.1
  filter_upwards [hmeet,hc.2.1.2.2,floors d q hg,growth d U q hg] with G hm hjet hf hH
  intro l hl hu Z
  obtain ⟨C,R,h⟩ := hm l hl hu
  obtain ⟨u,hn,hm',hd,F,hl₀,hd₀,hp₀,hk₀⟩ := exactRange178 (G := G) d b p v hp l k C R
  refine ⟨_,hm',hd,fullJets d p v (q G) Z _ F,?_,h u hd F hl₀ hd₀ hp₀ hk₀ Z⟩
  exact fromFirst d b t U p v (q G) l Z _ _
    (fullSupply d b p v (q G) l Z _ F hjet hf hH.1.le ((dividesLater b.pr l k).trans hd))

/-- The original tail in the entire nonpositive-overlap case. -/
theorem nonpositive178 (hp : p ∈ b.pr) (hc : calibrated d b U sys q)
    (hle : overlap d b t p v ≤ 0) : rowTail d b t U p v q hp := by
  refine actual178 d b t U p v sys q hp hc 1 one_pos (.of_forall ?_)
  intro G l _ _
  refine ⟨0,fun _ => 0,?_⟩
  intro u _ _ h F _ _ _ _ Z j
  refine le_trans ((Asymptotic.const_nonpos).mpr
    (mul_nonpos_of_nonneg_of_nonpos (q G).out.mass_pos.le hle)) ?_
  apply sub_nonneg.mpr
  apply Probe.len_mono
  exact le_inf (le_inf le_sup_left le_sup_left) le_sup_left

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual178
#print axioms Erdos366.Skeleton.Neutral.nonpositive178
