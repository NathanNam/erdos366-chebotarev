import OrientReciprocal
import OrientMass

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (v : PPlace K p.val) {i j : Fin N}

def edge (v : PPlace K p.val) (i j : Fin N) (g h : Aut K) :=
  1 / (p.val:ℝ)^i.val * fullKernel v i j g h

def rect (v : PPlace K p.val) (i j : Fin N) (x y : Aut K → ℝ) :=
  ∑ g, ∑ h, edge v i j g h * y h * x g

theorem edge_sym (i j : Fin N) (g h : Aut K) :
    edge v i j g h = edge v j i h g := kernel_reciprocal v i j g h

theorem rect_sym (i j : Fin N) (x y : Aut K → ℝ) :
    rect v i j x y = rect v j i y x := by
  unfold rect
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun g _ => ?_
  rw [edge_sym v i j,mul_right_comm]

theorem rect_full (a : Fin N → Aut K → ℝ) :
    fullTotal v a = (∑ i, ∑ j, rect v i j (a i) (a j)) / 2 := by
  simp only [fullTotal,rect,edge,mul_sum,mul_assoc]

theorem edge_mass (hij : i < j) (g : Aut K) :
    ∑ h, edge v i j g h = 1 / (p.val:ℝ)^j.val := by
  unfold edge
  rw [← mul_sum]
  exact (discounted_mass v hij g g).1

theorem edge_column (hij : i < j) (h : Aut K) :
    ∑ g, edge v j i h g = 1 / (p.val:ℝ)^j.val := by
  unfold edge
  rw [← mul_sum]
  exact (discounted_mass v hij h h).2

theorem positive_partner (hij : i < j) (g : Aut K) :
    ∃ h, 0 < fullKernel v i j g h := by
  by_contra! h
  have hz := sum_nonpos (s:=univ) (fun h' _ => h h')
  rw [low_mass v hij] at hz
  have hh : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  exact (show 0 < 1 / (p.val:ℝ)^(j.val-i.val) by positivity).not_ge hz

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms rect_sym
#print axioms rect_full
#print axioms edge_mass
#print axioms edge_column
#print axioms positive_partner
