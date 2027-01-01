import SK1340End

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


open Finset WindowPrice Profile Sensor ScaledModel ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 5100000
set_option maxRecDepth 67000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {n : ℕ} {A : Fin n → Test1162 K} {a : ℝ}
    (pp : ∀ i, Page1181 (A i) a) (S c : ℝ)
    {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T}
    {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
    {y : ∀ j, T j → sample1254 pp}
    (he : (sheets1254 pp L (shifts1256 A a S c)).Ext Γ y)

open Asymptotic
attribute [local instance] OAI.NumberTheory.Beal.bose
variable (C : Cascade1162 A) {F : Type} [Field F] (η : K →+* F) (σ : F →+* L.B)
    (hσ : σ.comp η = L.emb)
    (hc : ∀ i, c + ((A i).level:ℝ)*S ≤ a)
    (hΔ : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u)
      (Γ.shift (fun _ => up c)) Δ)
    (P : Finset Nat.Primes)
local notation "V" => Fin (Cascade1162.n C+1) × Fin (Cascade1162.m C)
variable (w : ∀ j, Body (L.series.lab j) (sample1254 pp × (Fin (C.n+1) × Fin C.m → alphabet998 L P j)))
    (h : Fin (C.n+1) × Fin C.m → ℝ)

include he hc hΔ hσ in
theorem upper1341 (B E : ℝ) (hB : 0 ≤ B) (hS : 0 ≤ S) (ha : -a ≤ S)
    (hr : let q := fun k => (w k).comap
            (fun x : T k × (V → alphabet998 L P k) => (y k x.1,x.2))
          let sen := fun m => sensor1037 C.sector (fun j => alphabet998 L P (m,j)) h
            (Δ m) (fun j => q (m,j))
          let d := signal1162 C η
          let R := fun _ : L.ι => Env.atom C.sector (values1035 d)
          let g := fun (k : Fin C.n) (i : Fin C.m) (x : values1035 d) => x.val (k,i)
          let proj := fun _ : L.ι => (id : values1035 d → values1035 d)
          let p := actual1035 d (test1335 L pp)
          let s := max (start1162 C S) ((C.n:ℝ)*S+B) - start1162 C S
          let win := fun m => window1037 ((Δ m).shift (fun _ => up s))
            (layers1042 C.sector R σ proj C.edge (fun k i => levels1162 C S k i + s) g m)
            (fun j x => p (m,j) (y (m,j) x))
          let u := LocalModel.U L.B
          (∀ᶠ m in L.u, Tendsto (sen m) u (𝓝 (real1046 u (sen m))) ∧
            Tendsto (win m) u (𝓝 (real1046 u (win m)))) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u,
            real1046 u (sen m) - deduct1162 C L S P m - real1046 u (win m) ≤ E + ε) :
    let R := fresh1330 C.sector (alphabet998 L P) h w
    (attach1247 R (Γ.shift (fun _ => up c)) y).price -
      (Γ.shift (fun _ => up c)).price - charge1336 L S C P -
      Γ.eval (req1336 L pp S c C) y ≤ Asymptotic.const L.U E := by
  intro R
  have hy : Γ.Assigns (fun _ => pageEnv1195 pp) y :=
    (assigned1254 pp L _ (fun i => sub_nonneg.mpr (hc i))).ext he
  have ha' := actual1335 L pp S c he C η B hB hS ha
  have hw := window1333 L C (test1335 L pp) (pages1335 L pp) η σ hσ y S c
    (max (start1162 C S) ((C.n:ℝ)*S+B) - start1162 C S) hy hΔ ha'
  have hs := sensor1332 C.sector P h w hΔ y
  have e := upper1329 _ _ (deduct1162 C L S P) E hr.1 hr.2
  erw [← hw,← hs]
  exact e


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper1341
