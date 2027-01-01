import SK644End
import SK295Run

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

variable {Z : Type} {r : ℝ} {s : Erdos366.Change.Stage ι}
  {R : Matrix ι ι ℂ}

open Erdos366.Change

def roll645 (ω : ℂ) (w : ι → ℂ) (x : Z) :
    (ds : List (Erdos366.Change.Node Z ι)) →
    (Fin ds.length → Fin N) → Erdos366.Change.Stage ι
  | [],_ => ⟨0,w,0⟩
  | D::ds,p => Erdos366.Change.step D (turned ((ω^(p 0).val) • D.rot x)
      (roll645 ω w x ds (fun i => p i.succ)))

theorem good645 (hw : IsPrimitiveRoot ω N) (hn : 0 < N) (w : ι → ℂ) (x : Z)
    (ds : List (Erdos366.Change.Node Z ι)) (hu : ∀ D ∈ ds, (D.rot x)ᴴ * D.rot x = 1)
    (p : Fin ds.length → Fin N) : Erdos366.Change.Good (roll645 ω w x ds p) := by
  induction ds with
  | nil => simp [roll645,Erdos366.Change.Good,IsSymm]
  | cons D ds ih =>
    have hg := ih (fun a ha => hu a (List.mem_cons_of_mem _ ha)) (fun i => p i.succ)
    exact (node644 D hg (hu D List.mem_cons_self) (z:=ω^(p 0).val)
      (by rw [norm_pow,hw.norm'_eq_one hn.ne',one_pow])).1

theorem toll645 (D : Erdos366.Change.Node Z ι) :
    0 ≤ (increment D.C 0 0 D.h).re := by
  refine le_trans ?_ (base637 (C:=D.C) le_rfl D.h)
  exact mul_nonneg (sub_nonneg.mpr D.strict.le) (sq_nonneg _)

theorem list645 (hw : IsPrimitiveRoot ω N) (w : ι → ℂ) (x : Z)
    (ds : List (Erdos366.Change.Node Z ι)) (hu : ∀ D ∈ ds, (D.rot x)ᴴ * D.rot x = 1)
    (hc : ∀ D ∈ ds, ‖D.C‖ ≤ r) (hr₀ : 0 ≤ r) (hr : r < 1)
    (k : ℕ) (hk : 0 < k) (hn : 2*k+2 < N) :
    (𝔼 p : Fin ds.length → Fin N, Q (roll645 ω w x ds p).X (roll645 ω w x ds p).W) ≤
      (1+loss642 r k)^ds.length * ((star w ⬝ᵥ w).re + (constants ds).re) := by
  have : NeZero N := ⟨by omega⟩
  have h₁ : 1 ≤ 1+loss642 r k := le_add_of_nonneg_right (by
    unfold loss642
    exact div_nonneg (by positivity) (sq_nonneg _))
  induction ds with
  | nil => simp [roll645,constants,Q_zero]
  | cons D ds ih =>
    have hu' (a) (ha : a ∈ ds) := hu a (List.mem_cons_of_mem D ha)
    have h₀ := ih hu' (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    refine (split295 (n:=ds.length) (Y:=Fin N) (fun p =>
      Q (roll645 ω w x (D::ds) p).X (roll645 ω w x (D::ds) p).W)).le.trans ?_
    have hh (t : Fin ds.length → Fin N) :
        (𝔼 j : Fin N, Q (roll645 ω w x (D::ds) (Fin.cons j t)).X
          (roll645 ω w x (D::ds) (Fin.cons j t)).W) ≤
        (1+loss642 r k)*(Q (roll645 ω w x ds t).X (roll645 ω w x ds t).W +
          (increment D.C 0 0 D.h).re) := by
      simpa only [roll645,Fin.cons_zero,Fin.cons_succ] using
        budget644 hw D (good645 hw (by omega) w x ds hu' t) (hu D List.mem_cons_self)
          (hc D List.mem_cons_self) hr k hk hn
    refine (expect_le_expect (fun t _ => hh t)).trans ?_
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const,List.length_cons,pow_succ',
      mul_assoc,constants,Complex.add_re,← increment_zero]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h₁)
    rw [← add_assoc,mul_add]
    exact add_le_add h₀ (le_mul_of_one_le_left (toll645 D) (one_le_pow₀ h₁))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.roll645
#print axioms Erdos366.Skeleton.Neutral.good645
#print axioms Erdos366.Skeleton.Neutral.toll645
#print axioms Erdos366.Skeleton.Neutral.list645
