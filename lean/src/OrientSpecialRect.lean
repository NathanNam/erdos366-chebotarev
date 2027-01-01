import OrientSpecial
import OrientRect
import OrientLift

/-! For unequal shifts at the distinguished prime the rect factors
as soon as the lower-frequency weight depends only on the side.
The upper-frequency weight is arbitrary. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    {N : ℕ} {i j : Fin N}
variable (T : Slots K p.val) (v : PPlace K p.val)

theorem special_weighted (hij : i < j) (h : Aut K) (x : ℕ → ℝ) :
    (∑ g, fullKernel v j i h g * x (T.label g)) =
      (∑ a ∈ Ico 1 p.val, x a) / ((p.val:ℝ)-1) := by
  have hl (g : Aut K) : T.label g ∈ Ico 1 p.val := mem_Ico.mpr ⟨T.pos g,T.lt g⟩
  calc
    _ = ∑ a ∈ Ico 1 p.val, (∑ g ∈ univ.filter (fun g => T.label g = a),
        fullKernel v j i h g) * x a := by
      simp only [sum_mul,sum_filter]
      rw [sum_comm (s := Ico 1 p.val)]
      simp [hl]
    _ = _ := by
      rw [sum_div]
      refine sum_congr rfl fun a ha => ?_
      rw [special_side_mass T v hij h a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2]
      ring

theorem special_edge_row (hij : i < j) (h : Aut K) {x : Aut K → ℝ} (hx : Sided T x) :
    (∑ g, edge v j i h g * x g) =
      1 / (p.val:ℝ)^j.val * (∑ g, x g) / (Fintype.card (Aut K) : ℝ) := by
  let f : ℕ → ℝ := fun a => x (Function.invFun T.label a)
  have he (g : Aut K) : x g = f (T.label g) :=
    hx _ _ (Function.invFun_eq (f := T.label) ⟨g,rfl⟩).symm
  have hh (u : Aut K) : (∑ g, edge v j i u g * x g) =
      (1 / (p.val:ℝ)^j.val) * ((∑ a ∈ Ico 1 p.val, f a) / ((p.val:ℝ)-1)) := by
    simp only [edge,mul_assoc,he,← mul_sum,special_weighted T v hij u f]
  have hc : (Fintype.card (Aut K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_div_iff hc,mul_comm _ (Fintype.card (Aut K) : ℝ),← nsmul_eq_mul,
    ← card_univ (α := Aut K),← sum_const]
  rw [show (∑ _u : Aut K, ∑ g, edge v j i h g * x g) =
      ∑ u, ∑ g, edge v j i u g * x g from
      sum_congr rfl fun u _ => (hh h).trans (hh u).symm, sum_comm, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_mul]
  simp only [edge_sym v j i,edge_mass v hij]

theorem special_rect (hij : i < j) {x : Aut K → ℝ} (hx : Sided T x) (y : Aut K → ℝ) :
    rect v i j x y =
      (1 / (p.val:ℝ)^j.val * (∑ g, x g) / (Fintype.card (Aut K) : ℝ)) * (∑ h, y h) := by
  rw [rect_sym,rect,mul_sum]
  exact sum_congr rfl fun h _ => by rw [← sum_mul,special_edge_row T v hij h hx]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms special_weighted
#print axioms special_edge_row
#print axioms special_rect
