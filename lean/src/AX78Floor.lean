import AX78Moving


namespace Erdos366.DigitMotion
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}

theorem level_lower {m : ℕ} (j : Fin m) {z M : ℝ} (h : |z| ≤ M) :
    -M ≤ level j z := by
  have a : (j.val : ℝ) < m := by exact_mod_cast j.isLt
  have b : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) a
  apply (le_div_iff₀ b).mpr
  nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self z).trans h)
    (Nat.cast_nonneg (α := ℝ) j.val),
    mul_le_mul_of_nonneg_right a.le ((abs_nonneg z).trans h)]

theorem pi_ext {κ : Type} [Fintype κ] {C : κ → α → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx T (C j)) (j : κ) :
    (Γ j).Ext (Ctx.pi Γ) (fun _ x => x j) := by
  refine ⟨.of_forall fun _ _ _ _ h => h j,.of_forall fun i => ?_⟩
  rw [Ctx.pi_b, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  exact ⟨_,rfl⟩

theorem pi_floor {κ : Type} [Fintype κ] {C : κ → α → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx T (C j)) {s : α → Plane}
    (h : ∀ j, (Γ j).At (X := C j) s (fun _ => id)) :
    (Ctx.pi Γ).At (X := fun i => ∀ j, C j i) s (fun _ => id) :=
  (Ctx.at_pi (X := C)).mpr fun j => (h j).ext (pi_ext Γ j)

theorem common_floor (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ)
    {z M : ℝ} (h : |z| ≤ M) :
    (motion T tag k d z).At (X := fun _ => ∀ n, Words k (d n))
      (fun _ => up (-M)) (fun _ => id) := by
  unfold motion
  refine pi_floor _ fun n => pi_floor _ fun v => pi_floor _ fun j => ?_
  have a : (single T (tag n) (k v) (level j z)).At (X := fun _ => k v)
      (fun _ => up (level j z)) (fun _ => id) :=
    Ctx.at_body (.of_forall fun _ => by simp [single])
  exact a.cool (.of_forall fun _ _ => by simpa using level_lower j h)

end
end Erdos366.DigitMotion
