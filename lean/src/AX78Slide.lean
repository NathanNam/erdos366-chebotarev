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

theorem level_mix {m : ℕ} (j : Fin m) (x y t : ℝ) :
    up (level j ((1-t)*x+t*y)) =
      (1-t) • up (level j x) + t • up (level j y) := by
  rw [← up_mul, ← up_mul, ← up_add]
  congr 1
  unfold level
  ring

theorem pi_slide {κ : Type} [Fintype κ] {C : κ → α → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    {Γ Δ Ξ : ∀ j, Ctx T (C j)} {t : ℝ} {i : α}
    (a : ∀ j, Body.Slide t ((Γ j).b i) ((Δ j).b i) ((Ξ j).b i)) :
    Body.Slide t ((Ctx.pi Γ).b i) ((Ctx.pi Δ).b i) ((Ctx.pi Ξ).b i) :=
  Body.slide_sum _ fun j _ => (a j).comap _

theorem motion_slide (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (x y t : ℝ) (i : α) :
    Body.Slide t ((motion T tag k d x).b i) ((motion T tag k d y).b i)
      ((motion T tag k d ((1-t)*x+t*y)).b i) := by
  unfold motion
  refine pi_slide fun n => pi_slide fun v => pi_slide fun j => ?_
  simp only [single,level_mix]
  exact Body.slide_tap ..

end
end Erdos366.DigitMotion
