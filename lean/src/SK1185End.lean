import SK1162Product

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


open Matrix Finset Erdos366.Chain Erdos366.Noise
open scoped MatrixOrder ComplexOrder ComplexConjugate
attribute [local instance] Test1162.fx Test1162.nx
set_option maxHeartbeats 6000000
set_option maxRecDepth 80000
variable {D H : Type} [Fintype D] [DecidableEq D]

def cc1185 (A : Matrix D D ℂ) := Aᴴᵀ

omit [Fintype D] [DecidableEq D] in
theorem entry1185 (A : Matrix D D ℂ) (i j : D) :
    cc1185 A i j = conj (A i j) := rfl

omit [DecidableEq D] in
theorem times1185 (A B : Matrix D D ℂ) :
    cc1185 (A * B) = cc1185 A * cc1185 B := by
  rw [cc1185,conjTranspose_mul,transpose_mul]
  rfl

theorem inv1185 (A : Matrix D D ℂ) : cc1185 A⁻¹ = (cc1185 A)⁻¹ := by
  rw [cc1185,conjTranspose_nonsing_inv,transpose_nonsing_inv]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem adj1185 (A : Matrix D D ℂ) : cc1185 Aᴴ = (cc1185 A)ᴴ := rfl

omit [Fintype D] [DecidableEq D] in
theorem pd1185 {A : Matrix D D ℂ} (h : A.PosDef) : (cc1185 A).PosDef := by
  rw [cc1185,h.isHermitian.eq]
  exact h.transpose

variable (B : Link H D)
theorem residual1185 :
    cc1185 (B.G - B.Kᴴ * (B.G.map star)⁻¹ * B.K) =
    cc1185 B.G - (cc1185 B.K)ᴴ * ((cc1185 B.G).map star)⁻¹ * cc1185 B.K := by
  have sub (A C : Matrix D D ℂ) : cc1185 (A-C) = cc1185 A - cc1185 C := by
    ext i j
    simp only [entry1185,Matrix.sub_apply,map_sub]
  rw [sub,times1185,times1185,inv1185,adj1185]
  rfl

def reverse1185 : Link H D where
  e := B.e
  l := B.l
  U := cc1185 B.U
  L := cc1185 B.L
  G := cc1185 B.G
  K := cc1185 B.K
  gp := pd1185 B.gp
  ks := by
    apply Matrix.ext
    intro i j
    exact congrArg (star : ℂ → ℂ) (congrFun (congrFun (show B.Kᵀ = B.K from B.ks) i) j)
  pd := (residual1185 B) ▸ pd1185 B.pd
  gu := by
    have e := congrArg cc1185 B.gu
    rw [times1185,inv1185,inv1185,adj1185] at e
    exact e
  gl := by
    have e := congrArg cc1185 B.gl
    rw [times1185,adj1185,residual1185] at e
    exact e
  hi := B.hi
  hu i j h := B.hu i j (by intro e; exact h (by rw [entry1185,e,map_zero]))

omit [DecidableEq D] in
theorem form1185 (A : Matrix D D ℂ) (x y : D → ℂ) :
    (star x ⬝ᵥ cc1185 A *ᵥ star y).re = (x ⬝ᵥ A *ᵥ y).re := by
  have h : star x ⬝ᵥ cc1185 A *ᵥ star y = conj (x ⬝ᵥ A *ᵥ y) := by
    simp only [Matrix.mulVec,dotProduct,entry1185,map_sum,map_mul,Pi.star_apply,
      Complex.star_def]
  rw [h,Complex.conj_re]

theorem charge1185 {X : Type} [Fintype X] (x : X → D → ℂ) :
    charge746 (reverse1185 B) (fun z => star (x z)) = charge746 B x := by
  have tr : (cc1185 B.G).trace.re = B.G.trace.re := by
    have e : (cc1185 B.G).trace = conj B.G.trace := by simp [Matrix.trace,entry1185]
    rw [e,Complex.conj_re]
  unfold charge746
  change (rmean (fun z => (star (star (x z)) ⬝ᵥ cc1185 B.G *ᵥ star (x z)).re -
    (star (x z) ⬝ᵥ cc1185 B.K *ᵥ star (x z)).re) + (cc1185 B.G).trace.re)/2 = _
  simp only [form1185,tr]

theorem tax1185 (p q : D → ℝ) : tax807 p q (reverse1185 B) = tax807 p q B := by
  simp only [tax807,reverse1185,entry1185,Complex.conj_re]

variable {K : Type} [Field K] [NumberField K] {t : ℕ} (T : Fin t → Test1162 K)
  (C : Cascade1162 T)

def conjugate1185 : Cascade1162 T where
  n := C.n
  m := C.m
  hn := C.hn
  hm := C.hm
  page := C.page
  advance := C.advance
  col := C.col
  sector := C.sector
  edge := C.edge
  distinct := C.distinct
  legs := C.legs
  μ j v := star (C.μ j v)
  link j v := reverse1185 (C.link j v)
  outgoing := C.outgoing
  lower j v i k h := C.lower j v i k (by
    intro he
    apply h
    change cc1185 (C.link j v).L i k = 0
    rw [entry1185,he,map_zero])
  diag j v i := by
    obtain ⟨a,b,c,d⟩ := C.diag j v i
    simp only [reverse1185,entry1185,Complex.conj_re,Complex.conj_im,b,d,neg_zero,a,c,and_self]

theorem same1185 (v : InfinitePlace K) (φ : K →+* ℂ) :
    nodeTotal1162 T (conjugate1185 T C) v (ComplexEmbedding.conjugate φ) =
    nodeTotal1162 T C v φ := by
  have hx (j : Fin C.n) :
      (fun x : (T (C.page j)).X => fun i =>
        ComplexEmbedding.conjugate φ (arg1162 (T (C.page j)) (C.col j i) x) -
          star (C.μ j v) i) =
      (fun x => star (fun i => φ (arg1162 (T (C.page j)) (C.col j i) x) - C.μ j v i)) := by
    funext x i
    simp [ComplexEmbedding.conjugate_coe_eq]
  simp only [nodeTotal1162,conjugate1185,hx]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun j _ => ?_)) rfl
  exact congrArg₂ (· + ·)
    (charge1185 (C.link j v) (fun x i =>
      φ (arg1162 (T (C.page j)) (C.col j i) x) - C.μ j v i))
    (tax1185 (C.link j v) (fun i => C.sector.mass / C.edge j.castSucc i)
      (fun i => C.sector.mass / C.edge j.succ i))

variable {φ : InfinitePlace K → (K →+* ℂ)} (P₀ : Partition1162 T φ)

def reflect1185 : Partition1162 T (fun v => ComplexEmbedding.conjugate (φ v)) where
  k := P₀.k
  c a := conjugate1185 T (P₀.c a)
  disjoint := P₀.disjoint
  r := P₀.r
  unchanged := P₀.unchanged
  legal u i := by
    have h := P₀.legal u i
    cases e : P₀.r u i <;> simp only [e,ComplexEmbedding.conjugate_coe_eq,
      Complex.norm_conj] at h ⊢ <;> exact h

theorem arch1185 (v : InfinitePlace K) :
    arch1162 T (reflect1185 T P₀) v = arch1162 T P₀ v := by
  have h (u : Fin t) (i : Fin (T u).m) :
      modeM1162 (T u) i (ComplexEmbedding.conjugate (φ v)) = modeM1162 (T u) i (φ v) := by
    simp only [modeM1162,ComplexEmbedding.conjugate_coe_eq,Complex.norm_conj]
  simp only [arch1162,reflect1185,same1185,h]
  all_goals rfl

theorem orientation1185 (hp : ∀ v, InfinitePlace.mk (φ v) = v) (τ : K →+* ℂ) :
    ∃ (ψ : InfinitePlace K → (K →+* ℂ)) (Q : Partition1162 T ψ),
      (ψ = φ ∨ ψ = fun v => ComplexEmbedding.conjugate (φ v)) ∧
      ψ (InfinitePlace.mk τ) = τ ∧ Q.r = P₀.r ∧
      ∀ v, arch1162 T Q v = arch1162 T P₀ v := by
  rcases InfinitePlace.mk_eq_iff.mp (hp (InfinitePlace.mk τ)) with e | e
  · exact ⟨φ,P₀,Or.inl rfl,e,rfl,fun _ => rfl⟩
  exact ⟨_,reflect1185 T P₀,Or.inr rfl,e,rfl,arch1185 T P₀⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cc1185
#print axioms Erdos366.Skeleton.Neutral.entry1185
#print axioms Erdos366.Skeleton.Neutral.times1185
#print axioms Erdos366.Skeleton.Neutral.inv1185
#print axioms Erdos366.Skeleton.Neutral.adj1185
#print axioms Erdos366.Skeleton.Neutral.pd1185
#print axioms Erdos366.Skeleton.Neutral.residual1185
#print axioms Erdos366.Skeleton.Neutral.reverse1185
#print axioms Erdos366.Skeleton.Neutral.form1185
#print axioms Erdos366.Skeleton.Neutral.charge1185
#print axioms Erdos366.Skeleton.Neutral.tax1185
#print axioms Erdos366.Skeleton.Neutral.conjugate1185
#print axioms Erdos366.Skeleton.Neutral.same1185
#print axioms Erdos366.Skeleton.Neutral.reflect1185
#print axioms Erdos366.Skeleton.Neutral.arch1185
#print axioms Erdos366.Skeleton.Neutral.orientation1185
