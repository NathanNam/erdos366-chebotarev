import AX78Price
import AX78Slide


namespace Erdos366.DigitMotion
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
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
variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {x y t : ℝ}

theorem baseline_mix (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (x y t : ℝ) :
    (motion T tag k d ((1-t)*x+t*y)).price =
      (1-t) • (motion T tag k d x).price + t • (motion T tag k d y).price := by
  simp only [price_motion,add_mul,mul_assoc,map_add]
  rw [← Asymptotic.const_mul, ← Asymptotic.const_mul]


theorem same_env (T : Series u) (tag : β → Sector) (k : V → Type)
    [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)] (d : β → V → ℕ) (x y : ℝ) :
    (motion T tag k d x).A = (motion T tag k d y).A := by
  funext i
  simp only [motion,Ctx.pi_A,single]

variable {P X : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Γ Δ Ξ : Ctx T P} {A₀ : ∀ i, Env (X i)} {f : ∀ i, P i → X i}
    {L H W : Internal.Read T A₀}

/-- All three contexts may vary. The map on letters is fixed. -/
theorem blend_bound (e₀ : Γ.A = Ξ.A) (e₁ : Δ.A = Ξ.A)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ᶠ i in u, Body.Slide t (Γ.b i) (Δ.b i) (Ξ.b i))
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price)
    (a : Γ.Assigns A₀ f) (b : Δ.Assigns A₀ f) (c : Ξ.Assigns A₀ f)
    (h : Internal.Read.Blend t L H W) :
    Ξ.eval W f ≤ (1-t) • Γ.eval L f + t • Δ.eval H f := by
  simp only [h.hm c, h.h₀ a, h.h₁ b, smul_sub, sub_add_sub_comm, hp, h.fee]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  refine Ctx.price_slide ht (by funext; simp [e₀]) (by funext; simp [e₁]) ?_
  filter_upwards [hb,h.slide] with i hi hs
  exact (hi.comap Prod.fst).add (hs.comap (fun p : P i × h.Y i => (f i p.1,p.2)))

/-- Pass from a common blend to the library's approximate interpolation
relation, testing at the two endpoint contexts and at the middle context. -/
theorem increment_bound (e₀ : Γ.A = Ξ.A) (e₁ : Δ.A = Ξ.A)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ᶠ i in u, Body.Slide t (Γ.b i) (Δ.b i) (Ξ.b i))
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price)
    (a : Γ.Assigns A₀ f) (b : Δ.Assigns A₀ f) (c : Ξ.Assigns A₀ f)
    (h : Internal.Read.Interp t L H W) :
    Ξ.eval W f ≤ (1-t) • Γ.eval L f + t • Δ.eval H f := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨k⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  refine (hm c).trans ?_
  have hk := (blend_bound e₀ e₁ ht hb hp a b c k).trans (add_le_add
    (smul_le_smul_of_nonneg_left (h₀ a) (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left (h₁ b) ht.1))
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul] at hk
  exact (add_le_add hk le_rfl).trans (by rw [add_assoc, ← map_add, add_halves])

end
end Erdos366.DigitMotion
