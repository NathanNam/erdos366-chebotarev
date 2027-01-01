import BH79Bound
import BH79Size

namespace Erdos366.SiteGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

/-- The sharp tree accounting and the source order of error, for one
realization of the vector, all heights simultaneously. -/
def Quote (D : ℕ) (d : ℝ) (t : Layout ambient J n) (z : Input T F J n) :=
  ∀ h : ℝ, 0 ≤ h →
    ∃ v : ℝ, charge z.ctx z.val h = Asymptotic.const u v ∧
      let Δ := h*J.mass*Real.log (Nat.card F)*n-v
      0 ≤ Δ ∧ Δ ≤ factorSum (plan t) * amount (reach D) d (Real.log (Nat.card F)) h n ∧
      Δ ≤ constant (reach D) D * h * J.mass * n * Real.log (Nat.card F) *
        ((Real.sqrt (n:ℝ))⁻¹ + d)

/-- Layouts are constructed and the bound applies to every layout with
the specified angular rule and every persistent choice of fragments. -/
def Convolution (T : Series u) (S : Shape) (d : ℝ) (J : Sector) (n : ℕ) :=
  (∃ t : Layout ambient J n, shape (plan t) = S ∧ Directed d t) ∧
  ∀ t : Layout ambient J n, shape (plan t) = S → Directed d t →
    allocation n (plan t) 0 ∧
    ∀ (F : Type) [Field F] [Finite F], (∃ z, Built T F t z) ∧
      ∀ z, Built T F t z → Quote (levels S) d t z

theorem convolution_bound (sat : Segre.Saturated T) {co : α → ℝ}
    (hc : Tendsto co (u : Filter α) atTop) (S : Shape)
    (s : Scale (reach (levels S)) d) (kn : 0 < n) (hn : 2^levels S ∣ n) :
    Convolution T S d (origin s) n := by
  constructor
  · obtain ⟨A,w⟩ := (lengths S n).mpr hn
    obtain ⟨t,e,k⟩ := realize s A (shape_room w)
    exact ⟨t,by rwa [e],k⟩
  intro t eq dt
  refine ⟨allocate _ _ _ (by simp),?_⟩
  intro F _ _
  refine ⟨construct T F hc t,?_⟩
  intro z b h hh
  obtain ⟨v,c,l,r⟩ := realized_price sat s dt (shape_room eq) b hh
  refine ⟨v,c,l,r,?_⟩
  have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  have k := large s t kn hq hh
  rw [← shape_depth,eq] at k
  exact r.trans k


end
end Erdos366.SiteGate
