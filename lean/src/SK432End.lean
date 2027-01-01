import SK431End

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


open Erdos366.Prices.Cut Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
  {F B : Type} [Field F] [Field B] (R : Rig F (P.Assign b) P.Term)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000


theorem mem432 {I : Type} [Fintype I] (Q : WindowPrice.Mux K A J I N)
    (b : ℝ) (i : I) (j : Fin (N+1)) (a : Q.Piece i) :
    (.inl ⟨i,j,some a⟩ : Var (Q.Assign b) Q.Term) ∈ noise298 Q b :=
  Finset.mem_image.mpr ⟨⟨i,j,a⟩,Finset.mem_univ _,rfl⟩

theorem pair432 (n : ℕ) (d : F) (V : P.Assign b → Data382 V₀ N) (x₀ : P.Assign b)
    (h : ∀ x, fixed417 P b d (V x))
    (hs : shared431 P b V x₀) (hl : local431 P b V)
    (v : AbsoluteValue B ℝ) (hv : IsNonarchimedean v)
    (σ : F →+* B) (z : Option ν[b] → B)
    {q : ℝ} (hq : 1 ≤ q) (hd : v (σ d) ≤ q)
    (hz : ∀ i ∈ U₀, v (z (some i)) = 1) :
    let φ := ev331 U₀ σ z
    let D : V₀ := MvPolynomial.X (Sum.inl none)
    let e := edge333 P b f₀
    (∀ i j, φ (e i j) ≠ 0 ∧ max 1 (v (φ D))*v (φ (e i j))*q^11 < 1) →
    ∃ (u : Fin N → V₀) (U : Fin 2 → Fin N → 𝓞 K → Seed b → B),
      (∀ j, v (φ (u j)) = 1) ∧ ∀ i,
      (∀ x, φ (output417 P b R n V i x) =
        R.signal σ (path430 P b f₀ φ u) i x +
        ∑ j, path430 P b f₀ φ u i (j.succ,some (P.core i)) *
          U i j (slot430 P b (partner431 i) j x).1 (slot430 P b (partner431 i) j x).2) ∧
      ∀ j x, v (U i j (slot430 P b (partner431 i) j x).1
        (slot430 P b (partner431 i) j x).2) < 1 := by
  intro φ D e he
  have hu {p : V₀} (hp : cleared416 U₀ d p) : v (φ p) ≤ q :=
    (control416 U₀ v hv σ z hz hp).trans hd
  have hj (i : Fin 2) (j : Fin N) : v (z430 P b f₀ φ i j) = 1 := by
    unfold z430 φ
    rw [insert331,MvPolynomial.eval₂Hom_X',Function.comp_apply]
    exact hz _ (mem432 P b i j.succ (P.core i))
  have hσ : φ.comp ((f₀).comp MvPolynomial.C) = σ := by
    ext a
    change ev331 U₀ σ z (ins331 U₀ (MvPolynomial.C a)) = _
    rw [insert331,MvPolynomial.eval₂Hom_C]
  obtain ⟨ha,hb⟩ := h x₀
  have hh := together431 P b R f₀ φ v hv n D V x₀ hs hl (fun _ => 1) (fun _ => one_ne_zero)
    (fun _ => by simpa only [inv_one,map_one] using hq) hj hq
    (fun j => ⟨hu (ha j).1,hu (ha j).2.1,hu (ha j).2.2.2.2.1,hu (ha j).2.2.2.2.2⟩)
    (fun j => ⟨hu (hb j).1,hu (hb j).2.1,hu (hb j).2.2.1,hu (hb j).2.2.2⟩)
    (fun j x => ⟨hu ((h x).1 j).2.2.2.1,hu ((h x).1 j).2.2.1⟩) he
  simpa only [hσ,mul_one,output417] using hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mem432
#print axioms Erdos366.Skeleton.Neutral.pair432
