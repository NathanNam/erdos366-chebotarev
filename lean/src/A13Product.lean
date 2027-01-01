import A13Test

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A K I X Y : Type} [Field K] [NumberField K] [Field A]
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {s : Finset (FinPlace K)}

omit [NumberField K] in
def Test.tensor (T U : Test K) : Test K where
  index := T.index × U.index
  fin := inferInstance
  sites := T.sites.prod U.sites
  entries := tmul T.entries U.entries
  nz := tmul_ne_zero T.nz U.nz
  integral x := (T.integral x.1).mul (U.integral x.2)

theorem loss_tensor (T U : Test K) {w : FinPlace K} (q : H.Sample i t w) :
    loss (T.tensor U) q = loss T q + loss U q := by
  have he : i ∘ tmul T.entries U.entries = tmul (i ∘ T.entries) (i ∘ U.entries) := by
    funext x
    exact map_mul i _ _
  simp only [loss, Test.tensor, he, H.real_tmul _ _ (T.map_ne i) (U.map_ne i),
    q.price.real_tmul _ _ (T.map_ne i) (U.map_ne i)]
  ring

theorem excess_tensor (T U : Test K) :
    (excess (H := H) (i := i) (t := t) (s := s) (T.tensor U)) =
      excess T + excess U := by
  funext P
  have he : Price.arch (T.tensor U).entries = Price.arch T.entries + Price.arch U.entries :=
    arch_tmul T.nz U.nz
  simp only [excess, cost, loss_tensor, mul_add, he, Pi.add_apply, Finset.sum_add_distrib]
  ring

def trivialTest (K : Type) [Field K] : Test K where
  index := Unit
  fin := inferInstance
  sites := Layout.atom 0 Unit
  entries := fun _ => 1
  nz h := one_ne_zero (congrFun h ())
  integral _ := isIntegral_one

theorem excess_trivial (P : Bundle H i t s) : excess (trivialTest K) P = 0 := by
  have he : i ∘ (trivialTest K).entries = fun _ => 1 := by funext x; exact map_one i
  have ha : Price.arch (trivialTest K).entries = 0 := arch_one
  let : Nonempty (trivialTest K).index := ⟨()⟩
  rw [excess, ha, mul_zero,sub_zero]
  apply Finset.sum_eq_zero
  intro w _
  rw [loss, he, FlexPrice.real, FlexPrice.real, H.val_one, (P w).price.val_one, sub_self, mul_zero]

end
end Erdos366.Prices.Laws
