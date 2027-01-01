import SK1221End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World

def gauge1222 (f g : M.I → M.B) (s : ℝ) := if s < 0 then g else f

theorem signed1222 (f g w : M.I → M.B) (A₁ B s : ℝ) (hB : 0 < B)
    (hf : ∀ᶠ m in M.u, (M.lab m).av (f m) = exp (-(A₁ / M.b m)))
    (hg : ∀ᶠ m in M.u, (M.lab m).av (g m) = exp (-((A₁+s) / M.b m)))
    (hw : ∀ᶠ m in M.u, (M.lab m).av (w m) = exp (-((A₁+B) / M.b m)))
    (h₀ : s = 0 → ∀ᶠ m in M.u, g m = f m)
    (D : 𝓞 K) (hD : D ≠ 0) :
    let q := max 0 (-s)
    let U := gauge1222 M f g s
    (∀ᶠ m in M.u, (M.lab m).av (U m) = exp (-((A₁-q)/M.b m))) ∧
      phase1221 M (fun m => f m/U m) q ∧
      phase1221 M (fun m => g m/U m * M.emb D) (κ * (-log (v.abv D)) + s + q) ∧
      phase1221 M (fun m => w m/U m) (B+q) := by
  intro q U
  have hq : 0 ≤ q := le_max_left ..
  have hU : ∀ᶠ m in M.u, (M.lab m).av (U m) = exp (-((A₁-q)/M.b m)) := by
    by_cases he : s < 0
    · simpa only [U,gauge1222,ite_eq_left he,q,max_eq_right (neg_nonneg.mpr he.le),
        sub_neg_eq_add] using hg
    simpa only [U,gauge1222,ite_eq_right he,q,
      max_eq_left (neg_nonpos.mpr (not_lt.mp he)), sub_zero] using hf
  have hd : phase1221 M (fun m => g m/U m) (s+q) := by
    refine divide1221 M g U (A₁-q) _ ?_ hU ?_
    · rwa [show A₁-q+(s+q) = A₁+s by ring]
    rcases lt_trichotomy s 0 with he|he|he
    · right
      simp [U,gauge1222,he]
    · right
      simpa [U,gauge1222,he] using h₀ he
    exact Or.inl (add_pos_of_pos_of_nonneg he hq)
  refine ⟨hU,?_,?_,?_⟩
  · refine divide1221 M f U (A₁-q) _ ?_ hU ?_
    · rwa [sub_add_cancel]
    by_cases he : s < 0
    · exact Or.inl ((neg_pos.mpr he).trans_le (le_max_right ..))
    right
    simp [U,gauge1222,he]
  · rw [show κ * (-log (v.abv D)) + s + q = s+q+κ * (-log (v.abv D)) by ring]
    exact clear1221 M _ hd D hD
  refine divide1221 M w U (A₁-q) _ ?_ hU (.inl (add_pos_of_pos_of_nonneg hB hq))
  rwa [show A₁-q+(B+q) = A₁+B by ring]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gauge1222
#print axioms Erdos366.Skeleton.Neutral.signed1222
