import SK1206End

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
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}


include hp in
theorem split1207 {f : ℝ → ℝ} (hf : Radial 0 f) :
    toll M I f = ∑ j : ↥p, toll M j.val f := by
  rw [← len_win M I hf, Probe.len_partition _ hp, ← Finset.sum_attach]
  refine sum_congr rfl fun j _ => ?_
  rw [M.win_res hf (hp.le j.property),len_win _ _ hf]

open MeasureTheory

theorem pieceBill1207 (J : Sector) (H S l u α β c q h : ℝ)
    (ht : (terminal1201 H S (H*l+α) (S*u+β) q).Valid)
    (hh : 0 ≤ h+S) (hd : 0 ≤ c+q) :
    let t₀ := terminal1201 H S (H*l+α) (S*u+β) q
    toll M J t₀.resid + toll M J (listen (h+S) (c+q) t₀.cap) =
      toll M J (lidCost1196 H S h l u α β c) := by
  intro t₀
  have h₁ := ht.radial_resid
  have h₂ := radial_listen hh hd ht.radial_cap
  rw [toll,toll,← Asymptotic.mk_add,toll]
  refine congrArg _ (funext fun k => ?_)
  rw [← integral_add (integral_ready (M.lab k.1) J (M.b k.1) h₁) (integral_ready (M.lab k.1) J (M.b k.1) h₂)]
  exact integral_congr_ae ((μ_ae_pos (M.lab k.1) J (M.b k.1)).mono fun r hr =>
    price1201 H S h l u α β c q r hr (ht.slope 0) hh hd)

include hp in
theorem jointBill1207 (H S l u α β c q : ℝ) (h : ↥p → ℝ)
    (ht : (terminal1201 H S (H*l+α) (S*u+β) q).Valid)
    (hh : ∀ j, 0 ≤ h j+S) (hd : 0 ≤ c+q) :
    let t₀ := terminal1201 H S (H*l+α) (S*u+β) q
    toll M I t₀.resid + (∑ j : ↥p, toll M j.val (listen (h j+S) (c+q) t₀.cap)) =
      ∑ j : ↥p, toll M j.val (lidCost1196 H S (h j) l u α β c) := by
  intro t₀
  rw [split1207 M hp ht.radial_resid, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => pieceBill1207 M j.val H S l u α β c q _ ht (hh j) hd

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1207
#print axioms Erdos366.Skeleton.Neutral.pieceBill1207
#print axioms Erdos366.Skeleton.Neutral.jointBill1207
