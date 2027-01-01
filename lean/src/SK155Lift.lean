import SK155OrderBase
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (b : Stage d) (τ : E →ₐ[ℚ] ℂ)
  (f : Option (Σ p : Nat.Primes, PPlace E p.val))

/-- The difference rows force the x component of each admissible column. -/
def freeLift (w : Coord n S → ℂ) : Current d → ℂ :=
  Sum.elim (fun i => (Real.exp (-scaledMass d i) : ℂ) *
    ∑ j, τ (b.rows i j : E) * w j) w

def fullRow : Current d → Current d → ℂ :=
  Sum.elim (fun i => Sum.elim
    (fun l => if i = l then (Real.exp (scaledMass d i) : ℂ) else 0)
    (fun j => -τ (b.rows i j : E))) (fun i => Sum.elim (fun _ => 0) (colRow d b τ f i))

theorem liftSize (w : Coord n S → ℂ) :
    (∑ c, ‖freeLift d b τ w c‖ ^ 2) = rawQ d b τ w := by
  rw [Fintype.sum_sum_type, rawQ]
  refine congrArg (· + ∑ j, ‖w j‖^2) (sum_congr rfl fun i _ => ?_)
  change ‖(Real.exp (-scaledMass d i):ℂ) * _‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Real.exp_add,
    show -scaledMass d i + -scaledMass d i = -2 * scaledMass d i by ring]

theorem firstDot (i : Padded d) (w : Current d → ℂ) :
    (∑ c, fullRow d b τ f (.inl i) c * w c) = 0 ↔
      w (.inl i) = freeLift d b τ (fun j => w (.inr j)) (.inl i) := by
  simp only [Fintype.sum_sum_type,fullRow,Sum.elim_inl,Sum.elim_inr,
    ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,neg_mul,sum_neg_distrib,
    ← sub_eq_add_neg,sub_eq_zero,freeLift,Real.exp_neg,Complex.ofReal_inv]
  have hn : (Real.exp (scaledMass d i):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  constructor
  · intro h
    rw [← h,inv_mul_cancel_left₀ hn]
  · intro h
    rw [h,mul_inv_cancel_left₀ hn]

theorem secondDot (i : Coord n S) (w : Current d → ℂ) :
    (∑ c, fullRow d b τ f (.inr i) c * w c) =
      ∑ j, colRow d b τ f i j * w (.inr j) := by
  simp [Fintype.sum_sum_type,fullRow]

/-- Restriction to free y coordinates preserves the entire set of readings. -/
theorem freePeak (j : Coord n S) :
    peak (fun w : Current d → ℂ => ∑ c, ‖w c‖ ^ 2)
      (fun w => ∀ i, pureBefore d b.xOrd b.yOrd i (.inr j) →
        (∑ c, fullRow d b τ f i c * w c) = 0) (fullRow d b τ f (.inr j)) =
    peak (rawQ d b τ) (colPrev d b τ f j) (colRow d b τ f j) := by
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨w,hw,hm,rfl⟩
    let u : Coord n S → ℂ := fun j => w (.inr j)
    have hu : w = freeLift d b τ u := by
      funext c
      cases c with
      | inl i => exact (firstDot d b τ f i w).mp (hm (.inl i) trivial)
      | inr _ => rfl
    refine ⟨u,?_,fun i hi => ?_,congrArg norm (secondDot d b τ f j w)⟩
    · rw [← liftSize,← hu]
      exact hw
    · exact (secondDot d b τ f i w).symm.trans (hm (.inr i) hi)
  · rintro ⟨w,hw,hm,rfl⟩
    refine ⟨freeLift d b τ w, (liftSize d b τ w).trans_le hw,?_,
      congrArg norm (secondDot d b τ f j (freeLift d b τ w)).symm⟩
    rintro (i | i) hi
    · exact (firstDot d b τ f i _).mpr rfl
    · exact (secondDot d b τ f i (freeLift d b τ w)).trans (hm i hi)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.freePeak
