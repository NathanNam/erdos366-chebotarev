import SK1261End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open Gauss PowerPrice
variable (U : ∀ i, Win K (signal1256 Q i))
    (off α β : Ordinary1178 Q → ℝ) (δ : ∀ u, Fin (A u).m → ℝ)

abbrev coords1262 (i : Ordinary1178 Q) := keys1177 (mode1178 Q i)
abbrev labels1262 := Σ i, coords1262 Q i

section
variable {ν : M.I → Type} [∀ k, Finite (ν k)]
    (G : M.I → Arena F M.B) (w : ∀ k, ν k → ℝ) (j : ∀ k, labels1262 Q → ν k)

def coeff1262 (u : Fin 3) (i : Ordinary1178 Q) (k : M.I) :=
  (G k).x (w k) (j k ⟨i,pick1261 (mode1178 Q i) u⟩)

omit [CharZero F] [IsAlgClosed F] in
theorem eval1262 (hg : ∀ᶠ k in M.u, (G k).Generic (M.lab k).toPriceAt)
    (q : ∀ i, coords1262 Q i → ℝ)
    (hw : ∀ᶠ k in M.u, ∀ i z, w k (j k ⟨i,z⟩) = q i z / M.b k)
    (u : Fin 3) (i : Ordinary1178 Q) :
    ∀ᶠ k in M.u, (M.lab k).av (coeff1262 Q M G w j u i k) =
      exp (-(q i (pick1261 (mode1178 Q i) u) / M.b k)) := by
  filter_upwards [hg,hw] with k hk h
  rw [coeff1262,hk.av_x,h]

omit [CharZero F] [IsAlgClosed F] in
theorem equal1262 (i : Ordinary1178 Q) (hm : mode1178 Q i = true) :
    coeff1262 Q M G w j 1 i = coeff1262 Q M G w j 0 i := by
  funext k
  unfold coeff1262
  rw [(base1261 _ 0 0 0).2 hm]
end
theorem sampled1262 (hv : v.resPrime ∈ P₀)
    (hc : ∀ i, (U i).cut = (given1256 Q i).cut)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) =
      ((given1256 Q i).x z:K) / ((given1256 Q i).d:K))
    (ho : ∀ i, off i + 2*|(U i).slope v κ+tilt1257 Q δ i|/(band1178 Q i).lo ≤ a)
    (htie : ∀ i, tilt1257 Q δ i = 0 → mode1178 Q i = true)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : F →+* M.B) (c : ℝ),
    (∀ u, c + ((A u).level : ℝ)*S ≤ a) →
    ∀ {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} (p : ∀ k, D k → sample1254 pp),
    (sheets1254 pp M (shifts1256 A a S c)).Ext Γ p →
    ∀ (W : Read M.series (fun _ => pageEnv1195 pp))
      {ν : M.I → Type} [∀ k, Finite (ν k)] (G : M.I → Arena F M.B)
      (w : ∀ k, ν k → ℝ) (j : ∀ k, labels1262 Q → ν k)
      (q : ∀ i, coords1262 Q i → ℝ),
    (∀ᶠ k in M.u, (G k).Generic (M.lab k).toPriceAt) →
    (∀ᶠ k in M.u, ∀ i z, w k (j k ⟨i,z⟩) = q i z / M.b k) →
    (∀ i, let l := S^2*(band1178 Q i).lo + α i
          let u := S*(band1178 Q i).hi + β i
          (fun z => q i (pick1261 (mode1178 Q i) z)) =
            ![l,l+tilt1257 Q δ i,l+u]) →
    let f := coeff1262 Q M G w j 0
    let g := coeff1262 Q M G w j 1
    let e := coeff1262 Q M G w j 2
    let R := ordinary1253 P₀ M ι₀ U (band1178 Q) (oldTop1256 Q) a off α β
      (tilt1257 Q δ) (readOff1256 Q pp M) S (site1257 Q (a:=a) S c) f g e
    let C := prices1253 P₀ M (given1256 Q) U (band1178 Q) (oldTop1256 Q) a off α β
      (tilt1257 Q δ) S (site1257 Q (a:=a) S c)
    ∃ r : ℝ, |r| ≤ ε ∧
      amount1247 (attach1247 (joined1248 R) Γ p) (fun k y => p k y.1) W -
      amount1247 Γ p (W ⊔ ordinaryRequests1257 Q pp M S c δ) =
        (∑ i, C i) + Asymptotic.const M.U r := by
  have h := actual1258 (F:=F) (v:=v) (κ:=κ) Q pp P₀ U off α β δ hv hc hx ho ε hε
  filter_upwards [h] with S hS M ι₀ c hfloor D _ _ Γ p hp W ν _ G w j q hg hw hq
  have hvv (i : Ordinary1178 Q) (z : Fin 3) := eval1262 Q M G w j hg q hw z i
  refine hS M ι₀ c hfloor p hp W (coeff1262 Q M G w j 0)
    (coeff1262 Q M G w j 1) (coeff1262 Q M G w j 2) ?_ ?_ ?_ ?_
  · intro i
    have he := congrFun (hq i) 0
    exact (hvv i 0).mono fun k hk => hk.trans (congrArg (fun r => exp (-(r / M.b k))) he)
  · intro i
    have he := congrFun (hq i) 1
    exact (hvv i 1).mono fun k hk => hk.trans (congrArg (fun r => exp (-(r / M.b k))) he)
  · intro i
    have he := congrFun (hq i) 2
    exact (hvv i 2).mono fun k hk => hk.trans (congrArg (fun r => exp (-(r / M.b k))) he)
  intro i hi
  exact .of_forall (congrFun (equal1262 Q M G w j i (htie i hi)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coords1262
#print axioms Erdos366.Skeleton.Neutral.labels1262
#print axioms Erdos366.Skeleton.Neutral.coeff1262
#print axioms Erdos366.Skeleton.Neutral.eval1262
#print axioms Erdos366.Skeleton.Neutral.equal1262
#print axioms Erdos366.Skeleton.Neutral.sampled1262
