import AC21Graph

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
open Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {d n v : ℕ} [NeZero d] [NeZero n] [NeZero v]
  {α : Type} [Fintype α] {δ ε : Type} (b U : Plane)

omit [NumberField E] [NeZero n] [NeZero d] [NeZero v] in
theorem red_chain (hd : d ∣ n) (hv : v ∣ n) (hdv : d ∣ v) (x : ModO E n) :
    red E hdv (red E hv x) = red E hd x := by
  obtain ⟨a,rfl⟩ := modO_surjective x
  simp

omit [NumberField E] [NeZero n] [NeZero d] [NeZero v] in
theorem row_chain (hd : d ∣ n) (hv : v ∣ n) (hdv : d ∣ v)
    (a : α → 𝓞 E) (x : α → ModO E n) :
    row (dvd_refl d) a (coord α (red E hd) x) = red E hdv (row hv a x) := by
  change (∑ j, modO d (a j) * red E _ (red E hd (x j))) =
    Jets.reduce hdv (∑ j, modO v (a j) * red E hv (x j))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Jets.reduce_modO]
  rw [red_chain hd hd (dvd_refl d)]
  exact congrArg _ (red_chain hd hv hdv (x j)).symm

theorem return_onto (c : ℕ) [NeZero c] (hc : c.Coprime d) (hd : d ∣ c*d) :
    Function.Surjective ((coord α (red E hd)).comp (coord α (embed E c d))) := by
  have hu : IsCoprime (c:ModO E d) (d:ModO E d) := hc.cast
  rw [ModO.cast_self,isCoprime_zero_right] at hu
  apply Finite.surjective_of_injective
  intro x y he
  have eq (t : ModO E d) : red E hd (embed E c d t) = (c:ModO E d) * t := by
    obtain ⟨s,rfl⟩ := modO_surjective t
    rw [embed_modO,red_modO,map_mul,map_natCast]
  funext j
  have h : red E hd (embed E c d (x j)) = red E hd (embed E c d (y j)) := congrFun he j
  rw [eq,eq] at h
  exact hu.mul_left_cancel h

end
end Erdos366.Primary
