import SK1230End
import SK1031End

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
theorem shifted1231 (H S b l u₀ α β c q : ℝ) (h : ↥p → ℝ)
    (ht : (terminal1201 H S (H*l+α) (S*u₀+β) q).Valid)
    (ha : ∀ j, 0 ≤ h j+S) (hd : 0 ≤ c+q) (hb : 0 ≤ b+S) (hu : M.Val u q)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (hΓ : Γ.Assigns A₀ p₀) :
    let t₀ := terminal1201 H S (H*l+α) (S*u₀+β) q
    (Γ.shift (fun _ => up (b+S))).eval
      (capped1204 (A₀:=A₀) M (fun j => h j+S) (c+q) t₀ hp
        (fun k z => u k * x k z)) p₀ =
      Γ.eval (short1209 (A₀:=A₀) M hp H S b l u₀ α β c h x) p₀ := by
  intro t₀
  let Δ := Γ.shift (fun _ => up (b+S))
  have hf : Δ.At (fun _ => up (b+S)) p₀ := by
    unfold Δ
    rw [at_shift,sub_self]
    exact hΓ.2
  have hy : Δ.Assigns A₀ p₀ := ⟨hΓ.1,hf.cool (.of_forall fun _ _ => by simp [hb])⟩
  have eq := evaluation1031 hΓ (short1209 (A₀:=A₀) M hp H S b l u₀ α β c h x) hb
  have hm := original1209 M hp u H S b l u₀ α β c q h ht ha hd hb hu x hx (⊥ : Read M.series A₀)
  rw [Read.raise_bot hb,bot_sup_eq] at hm
  rw [← hm] at eq
  have he := earned1024 hy (capped1204 (A₀:=A₀) M (fun j => h j+S) (c+q) t₀ hp
    (fun k z => u k * x k z)) (fun _ => id) (up (b+S)) hf
  rw [sup_comm] at he
  exact he.symm.trans eq


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shifted1231
