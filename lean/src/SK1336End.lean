import SK1335End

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

def req1336 := request1192 L C (B:=fun _ => pageEnv1195 pp) (test1335 L pp) S c

def charge1336 := Asymptotic.mk L.U (fun j => deduct1162 C L S P j.1)

include he hc hΔ hσ in
theorem original1336 (B : ℝ)
    (hr : let q := fun k => (w k).comap
            (fun x : T k × (V → alphabet998 L P k) => (y k x.1,x.2))
          let sen := fun m => sensor1037 C.sector (fun j => alphabet998 L P (m,j)) h
            (Δ m) (fun j => q (m,j))
          ∀ᶠ d : ℝ in atBot, compare1162 C L S P L.u sen
            (windows1162 C L σ S Δ (fun j x => test1335 L pp j (y j x)) η d)
            (fun z => |z|) B) :
    let R := fresh1330 C.sector (alphabet998 L P) h w
    ∃ δ : ℝ, |δ| ≤ B/S ∧
      (attach1247 R (Γ.shift (fun _ => up c)) y).price -
        (Γ.shift (fun _ => up c)).price - charge1336 L S C P -
        Γ.eval (req1336 L pp S c C) y = Asymptotic.const L.U δ := by
  intro R
  obtain ⟨d,hd,hdc⟩ := (hr.and (eventually_le_atBot c)).exists
  have hy : Γ.Assigns (fun _ => pageEnv1195 pp) y :=
    (assigned1254 pp L _ (fun i => sub_nonneg.mpr (hc i))).ext he
  have hx := hy.map (local1333 L C (test1335 L pp) (pages1335 L pp) η)
  have hw := window1333 L C (test1335 L pp) (pages1335 L pp) η σ hσ y S c (-d)
    hy hΔ (low1331 _ hx hdc)
  have hw' : Asymptotic.mk L.U (fun j =>
      windows1162 C L σ S Δ (fun j x => test1335 L pp j (y j x)) η d j.1 j.2) =
      Γ.eval (req1336 L pp S c C) y := by
    simp only [windows1162,sub_eq_add_neg]
    exact hw
  have hs := sensor1332 C.sector P h w hΔ y
  obtain ⟨δ,hδ,e⟩ := absolute1329 _ _ (deduct1162 C L S P) (B/S) hd.1 hd.2
  refine ⟨δ,hδ,?_⟩
  rw [← hw']
  exact (congrArg (fun z => z - charge1336 L S C P -
    Asymptotic.mk L.U (fun j => windows1162 C L σ S Δ
      (fun j x => test1335 L pp j (y j x)) η d j.1 j.2)) hs.symm).trans e


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.req1336
#print axioms Erdos366.Skeleton.Neutral.charge1336
#print axioms Erdos366.Skeleton.Neutral.original1336
