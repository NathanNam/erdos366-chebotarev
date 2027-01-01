import SK1167Matrix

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


open Gauss MvPolynomial Erdos366.Hermite
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 1900000
set_option maxRecDepth 60000
variable {X D F ν : Type} [Field F] [Algebra ℚ F] [Fintype D] [DecidableEq D] {n : ℕ}
    (L : PriceModel) [Algebra ℚ L.K] (σ : F →+* L.K) (z : Option ν → L.K)
    (p : D → Fin (n+1) → ν) (b : ℕ)
    (Y : X → D → MvPolynomial (Option ν) F) (Z : Matrix D D (MvPolynomial ν F))


theorem block1167 (x : X → D → L.K) (hcard : n+1 = b^2)
    (hq : ∀ q, algebraMap ℚ L.K q ∈ L.int)
    (a : L.K) (ha : a ∈ L.int)
    (hm : ∀ i j, z (some (p i j)) ∈ L.int)
    (hZ : ∀ i j, eval₂Hom σ z (twist250 Z i j) ∈ L.int)
    (h : ∃ (T : Matrix D D L.K) (r : D → L.K), (∀ i j, T i j ∈ L.int) ∧
      (∀ i, r i ∈ L.int) ∧ ∀ u i, eval₂Hom σ z (Y u i) =
        x u i + (∑ j, T i j * x u j) + r i) (k : D → Fin (n+1)) :
    (fun u => a^b * eval₂Hom σ z (block1115 p b (Y u) Z k)) ∈
      (box1167 L b x).space := by
  obtain ⟨T,r,hT,hr,hY⟩ := h
  let m := fun i => marker1102 p (z ∘ some) i (k i)
  have hn (i) : L.av (m i) ≤ 1 := by
    unfold m marker1102
    split
    · rw [map_one]
    exact hm i _
  have he (u : X) :
      eval₂Hom σ z (block1115 p b (Y u) Z k) =
        (∏ i, m i) * hermiteR b (eval₂Hom σ z ∘ Y u)
          ((twist250 Z).map (eval₂Hom σ z)) (order1115 k) := by
    rw [block1115,map_mul,hermiteR_map,eval₂Hom_rename,map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold mark1115 m marker1102
    split <;> simp

  let A := (twist250 Z).map (eval₂Hom σ z)
  let f := fun u => a^b * hermiteR b
    (fun i => x u i + (∑ j, T i j * x u j) + r i) A (order1115 k)
  have hrow : (fun u => a^b * eval₂Hom σ z (block1115 p b (Y u) Z k)) = (∏ i, m i) • f := by
    funext u
    rw [he,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    have hy : eval₂Hom σ z ∘ Y u = fun i => x u i + (∑ j, T i j * x u j) + r i :=
      funext (hY u)
    rw [hy]
  have hmul : (∏ i, m i) ∈ L.int := L.int.prod_mem fun i _ => hn i
  rw [hrow]
  exact L.smul_mem hmul (hermite1167 L b x hq T r A a ha hT hr hZ hcard k)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.block1167
