import SK1220End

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

def phase1221 (f : M.I → M.B) (d : ℝ) : Prop :=
  (∀ᶠ m in M.u, f m ∈ (M.lab m).O) ∧
    M.Val (fun k => M.red k (f k.1)) d

theorem score1221 (f : M.I → M.B) (d : ℝ)
    (he : ∀ᶠ m in M.u, (M.lab m).av (f m) = exp (-(d / M.b m)))
    (hp : 0 < d ∨ ∀ᶠ m in M.u, f m = 1) :
    phase1221 M f d := by
  have ho : ∀ᶠ m in M.u, f m ∈ (M.lab m).O := by
    rcases hp with h|h
    · filter_upwards [he] with m hm
      apply (M.lab m).mem_O_of_lt
      rw [hm, exp_lt_one_iff, neg_neg_iff_pos]
      exact div_pos h (M.b_pos m)
    filter_upwards [h] with m hm
    rw [hm]
    exact one_mem _
  refine ⟨ho, f,?_, .of_forall fun _ => rfl,?_⟩
  · filter_upwards [he,ho] with m h h₁
    exact ⟨h₁,ne_zero_of_map (h.trans_ne (exp_pos _).ne')⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with m h
  rw [h,log_exp,neg_neg,mul_div_cancel₀ _ (M.b_pos m).ne']

theorem divide1221 (f g : M.I → M.B) (D d : ℝ)
    (hf : ∀ᶠ m in M.u, (M.lab m).av (f m) = exp (-((D+d) / M.b m)))
    (hg : ∀ᶠ m in M.u, (M.lab m).av (g m) = exp (-(D / M.b m)))
    (hp : 0 < d ∨ ∀ᶠ m in M.u, f m = g m) :
    phase1221 M (fun m => f m / g m) d := by
  apply score1221
  · filter_upwards [hf,hg] with m h k
    rw [map_div₀,h,k,← exp_sub]
    congr 1
    ring
  apply hp.imp_right
  intro h
  filter_upwards [h,hg] with m e k
  rw [e,div_self (ne_zero_of_map (k.trans_ne (exp_pos _).ne'))]

theorem clear1221 (f : M.I → M.B) {d : ℝ} (hf : phase1221 M f d)
    (D : 𝓞 K) (hD : D ≠ 0) :
    phase1221 M (fun m => f m * M.emb D) (d + κ * (-log (v.abv D))) := by
  have hO (m) : M.emb D ∈ (M.lab m).O := by
    obtain ⟨k,_⟩ := (LocalModel.U M.B).toFilter.nonempty_of_mem univ_mem
    exact (M.lab m).S_le_O k (M.emb_mem D m k)
  refine ⟨hf.1.mono fun m h => mul_mem h (hO m), (hf.2.mul (M.val_glob hD)).congr ?_⟩
  rw [M.eventually_iff]
  filter_upwards [hf.1] with m hm
  filter_upwards [(M.lab m).eventually_mem_S hm] with k hk
  rw [← M.red_emb (m,k) D]
  exact ((M.lab m).red_mul hk (M.emb_mem D m k)).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phase1221
#print axioms Erdos366.Skeleton.Neutral.score1221
#print axioms Erdos366.Skeleton.Neutral.divide1221
#print axioms Erdos366.Skeleton.Neutral.clear1221
