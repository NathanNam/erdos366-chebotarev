import SK1170Start
import SK1170Ordinary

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


section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (c : ∀ j, Body (L j).lab (X j))
set_option maxHeartbeats 3000000
set_option maxRecDepth 71000

variable {Λ : Type} [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (Q : Arena K B)
    (I : Λ → Sector) (N : Λ → ℕ) (F t : Λ → ℝ) (freq : ∀ a, ℕ → D a → ℝ)
    (P : Finset Nat.Primes) {J T : Ω → Type} [∀ j, Finite (J j)] [∀ j, Finite (T j)]
    (y : ∀ j, J j → ℝ) (f : ∀ j, T j → ℝ)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P (b j))
    {C R S ε β : ℝ}

include hb hr in
theorem cascade1170 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧ (c j).Sep ∧ ∀ a i k,
      (A j).Typed (I a) (x j a i k) ∧ (A j).Typed (I a) (w j a i k) ∧
      (∀ u, IsIntegral ℤ (x j a i k u)) ∧
      c j + Body.tap _ (up (clock967 (t a) S k - β)) (x j a i k) = c j ∧
      c j + Body.tap _ (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k) = c j) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let z := column1100 b Q N t freq P y f x w S ε
    let price := fun g : Ω → (Σ a, D a) → ℕ → ℝ =>
      Asymptotic.mk U (fun j =>
        (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (A j))
    price 0 - price (fun j => charges (fun _ => 1) α (b j) ε) ≤
      const U (ε * ∑ i, cost1082 R (m i) (α + log (m i)/2) S) := by
  intro m z price
  refine freeLoss1170 U L b hb hr A c (fun e : Σ a, D a => I e.1) z
    (fun e => N e.1) (fun e => F e.1) (fun e => freq e.1 0 e.2) (fun e => t e.1) α
    hC hc (fun e => hn e.1) hS (fun e => ht e.1) (fun e => hl e.1 e.2)
    (fun e => hi e.1) he ?_
  have hs := zero_le_one.trans ((le_max_left 1 (2*C)).trans hS.le)
  filter_upwards [ok] with j hj
  refine ⟨hj.2.1,?_⟩
  rintro ⟨a,i⟩
  have hscores := scores1098 N Q freq t S (b j) ε (y j) (f j) hj.1 (hb j) hs a i
    (fun k => hl' a k i)
  have hb₀ := bottom1099 hs hβ (hF a) (h a) (hh a) i
  have hu := hj.2.2 a i
  exact column1097 P (b j) Q.emb (roots1098 N Q freq t S (b j) ε (y j) (f j) a i)
    (x j a i) (w j a i) (L j).toPriceAt (A j) (c j) (I a)
    (fun k => clock967 (t a) S k - β) (fun k => height961 (h a) (clock967 (t a) S) k i)
    hj.2.1 hscores.1.le hscores.2 (fun k => (hu k).1) (fun k => (hu k).2.1)
    (fun k => (hu k).2.2.1) (fun k => (hu k).2.2.2.1) (fun k => (hu k).2.2.2.2)
    hb₀.1 hb₀.2
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
set_option maxHeartbeats 3000000
set_option maxRecDepth 71000

variable {Λ : Type} [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (Q : Arena K B)
    (I : Λ → Sector) (N : Λ → ℕ) (F t : Λ → ℝ) (freq : ∀ a, ℕ → D a → ℝ)
    (P : Finset Nat.Primes) {J : Ω → Type} [∀ j, Finite (J j)]
    (y : ∀ j, J j → ℝ) (T : ∀ j, Trial K (J j) (X j))
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P (b j))
    {C R S ε β : ℝ}


include hb hr in
theorem evaluated1170 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧ ∀ a i k,
      (T j).env.Typed (I a) (x j a i k) ∧ (T j).env.Typed (I a) (w j a i k) ∧
      (T j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (T j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let trial := trial1109 b N P T x w hx S
    let load := fun j => load1107 N (last999 (b j)) freq t S (b j) (y j) (fun _ => 1) α
    let price := fun δ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ))
    price 0 - price ε ≤ const U (ε * ∑ i, cost1082 R (m i) (α + log (m i)/2) S) := by
  intro m trial load price
  let c := fun j => rest1107 N (T j) Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) (fun _ => 1) α
  let f := fun j => fee1106 (D:=D) (n:=last999 (b j)) (fun _ => 1) α (b j)
  let z := column1100 b Q N t freq P y f x w S 0
  let bill := fun g : Ω → (Σ a, D a) → ℕ → ℝ => Asymptotic.mk U (fun j =>
    (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (T j).env)
  have hz : price 0 = bill 0 := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact original1108 N (T j) (mixed1109 b N P x w j) (letters1109 b N P x w hx j)
      Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) (fun _ => 1) α hj.1
  have heq : price ε = bill (fun j => charges (fun _ => 1) α (b j) ε) := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact price1108 N (T j) (mixed1109 b N P x w j) (letters1109 b N P x w hx j)
      Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) (fun _ => 1) α hj.1 ε
  rw [hz,heq]
  have hz' : z = column1100 b Q N t freq P y f x w S ε := by
    funext j e
    unfold z column1100
    rw [same1098 N Q freq t S (b j) ε]
  unfold bill
  rw [hz']
  refine cascade1170 U L b hb hr (fun j => (T j).env) c Q I N F t freq P y f x w
    α h hC hc hn hS ht hl hl' hi he hβ hF hh ?_
  filter_upwards [ok] with j hj
  refine ⟨hj.1,(embed1105 (T j) (aux1106 (D:=D) (n:=last999 (b j)) N)).body_sep Q
    (L j).toPriceAt (load j 0),?_⟩
  intro a i k
  obtain ⟨hs,hw,hts,htw⟩ := hj.2 a i k
  exact ⟨hs,hw,hx j a i k,
    absorbs1108 N (T j) Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) (fun _ => 1) α hts,
    absorbs1108 N (T j) Q (L j).toPriceAt (last999 (b j)) freq t S (b j) (y j) (fun _ => 1) α htw⟩
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B K : Type} [Field B] [CharZero B] [Field K] [CharZero K] [IsAlgClosed K] {p : Nat.Primes} {Ω : Type}
    (U : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℕ) (hb : ∀ j, 0 < b j)
    (hr : Rate U L (fun j => (b j:ℝ)))
    {X : Ω → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, (b j)^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (Q : Arena K B) (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P (b j))
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000

include hr in
theorem both1170 (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, 0 < l i) (hi₀ : ∀ i, 0 < (J₀ i).mass) (hq : ∀ i k, S^2*l i ≤ q i k)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧
      ((R j).Typed J₀ ∧ ∀ i, (R j).top i = S^2 ∧
        ∀ k, (R j).tap.Has (up (-S)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (R j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (R j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let T := fun j => cut1158 (R j) (b j) (hb j) (hsize j)
    let trial := trial1109 (fun j => (b j:ℝ)) N P T x w hx S
    let y := fun j δ => original1158 q mass (α+1/2) (b j) δ (X j)
    let load := fun j δ τ => load1107 N (last999 (b j)) freq t S (b j) (y j δ) (fun _ => 1) α τ
    let price := fun δ τ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ τ))
    price 0 0 - price ε ε ≤ const U (ε * ((∑ i, cost1082 1 (mass i) (α+1/2) S) +
      ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S)) := by
  intro m mass T trial y load price
  have ho : price 0 0 - price ε 0 ≤ const U (ε * ∑ i, cost1082 1 (mass i) (α+1/2) S) := by
    exact ordinary1170 U L b hb hr hsize R N (mixed1109 (fun j => (b j:ℝ)) N P x w)
      (letters1109 (fun j => (b j:ℝ)) N P x w hx) Q freq t (fun _ => 1) α q J₀ l
      ((le_max_left _ _).trans_lt hS) hl₀ hi₀ he hq (ok.mono fun _ hj => ⟨hj.1,hj.2.1⟩)
  have hca : price ε 0 - price ε ε ≤ const U (ε * ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S) := by
    exact evaluated1170 U L (fun j => (b j:ℝ)) (fun j => Nat.cast_pos.mpr (hb j)) hr Q
      I N F t freq P (fun j => y j ε) T x w α h hC hc hn hS ht hl hl' hi he hβ hF hh hx
      (ok.mono fun _ hj => ⟨hj.1,hj.2.2⟩)
  rw [mul_add,map_add,← sub_add_sub_cancel (price 0 0) (price ε 0) (price ε ε)]
  exact add_le_add ho hca
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {A : Gauss.System e} (Z : Zoom A) (v : FinPlace E) (hv : A.Valid)
    {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, 0 < j → j^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P j)
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β κ : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000


include hv v in
theorem frozenLoss1170 (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, 0 < l i) (hi₀ : ∀ i, 0 < (J₀ i).mass) (hq : ∀ i k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((R j).Typed J₀ ∧ ∀ i, (R j).top i = S^2 ∧
        ∀ k, (R j).tap.Has (up (-S)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (R j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (R j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => joint1106 N (cut1158 (R n) n hn (hsize n hn))
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P x w n) (last999 n) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P x w hx n)
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (original1158 q mass (α+1/2) n δ (X n)) (fun _ => 1) α δ
    Asymptotic.mk Z.U (fun j => κ/ε *
      (A.coldPrice (trial (Z.b j) (Z.b_pos j)) (load (Z.b j) 0) -
       A.coldPrice (trial (Z.b j) (Z.b_pos j)) (load (Z.b j) ε))) ≤
      const Z.U (κ * ((∑ i, cost1082 1 (mass i) (α+1/2) S) + ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S)) := by
  intro m mass trial load
  apply scale1159 _ _ _ _ hk he
  rw [transfer1159 Z v hv trial (fun n => load n 0),transfer1159 Z v hv trial (fun n => load n ε)]
  exact both1170 Z.U (Z.coldLab v).lab Z.b Z.b_pos (Z.coldLab v).rate
    (fun j => hsize _ (Z.b_pos j)) (fun j => R (Z.b j))
    N I F A.arena freq t P (fun j => x (Z.b j)) (fun j => w (Z.b j))
    q J₀ l α h hC hc hn hS ht hl hl' hi he hβ hF hh (fun j => hx (Z.b j))
    hl₀ hi₀ hq (Eventually.of_forall fun j => ⟨A.generic_lab _,ok _ (Z.b_pos j)⟩)
end

section
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {A : Gauss.System e} (Z : Zoom A) (v : FinPlace E) (hv : A.Valid)
    {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, 0 < j → j^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    (x : ∀ j a, D a → Fin (N a+1) → X j → K)
    (w : ∀ j a, D a → Fin (N a+1) → X j → letters996 P j)
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β κ : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000


include hv v in
theorem penaltyCharge1170 (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hx : ∀ j a i k u, IsIntegral ℤ (x j a i k u))
    (hl₀ : ∀ i, 0 < l i) (hi₀ : ∀ i, 0 < (J₀ i).mass) (hq : ∀ i k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((R j).Typed J₀ ∧ ∀ i, (R j).top i = S^2 ∧
        ∀ k, (R j).tap.Has (up (-S)) ((R j).coeff i k)) ∧ ∀ a i k,
      (R j).env.Typed (I a) (x j a i k) ∧ (R j).env.Typed (I a) (w j a i k) ∧
      (R j).tap.Has (up (clock967 (t a) S k - β)) (x j a i k) ∧
      (R j).tap.Has (up (height961 (h a) (clock967 (t a) S) k i)) (w j a i k)) :
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => joint1106 N (cut1158 (R n) n hn (hsize n hn))
      (mixed1109 (fun k : ℕ => (k:ℝ)) N P x w n) (last999 n) (S^2)
      (letters1109 (fun k : ℕ => (k:ℝ)) N P x w hx n)
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (original1158 q mass (α+1/2) n δ (X n)) (fun _ => 1) α δ
    let full := fun (n : ℕ) =>
      fee1076 (D:=D) (N:=N) (J:=Var (X n) ι) (fee1106 (D:=D) (n:=last999 n) (fun _ => 1) α n) +
        addFee1158 (D:=D) (N:=N) (n:=last999 n) (auxPay1158 (ι:=ι) mass (α+1/2) n (X n))
    ∀ η : ℝ, 0 < η → ∀ᶠ j in Z.U,
      let T := trial (Z.b j) (Z.b_pos j)
      let y := load (Z.b j) ε
      κ/ε * (T.price A.arena A.cold (y + (-ε) • full (Z.b j)) - T.price A.arena A.cold y) ≤
        κ * ((∑ i, cost1082 1 (mass i) (α+1/2) S) + ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S) + η := by
  intro m mass trial load full η hη
  have hloss := frozenLoss1170 Z v hv hsize R N I F freq t P x w q J₀ l hk α h
    hC hc hn hS ht hl hl' hi he hβ hF hh hx hl₀ hi₀ hq ok
  have eq (n : ℕ) : load n ε + (-ε) • full n = load n 0 := by
    have hz : original1158 q mass (α+1/2) n 0 (X n) =
        PowerPrice.extend (X n) (PowerPrice.wt q n) 0 := by
      funext z
      cases z <;> simp [original1158,PowerPrice.extend,charges]
    unfold load load1107
    rw [hz]
    exact clean1158 q mass (α+1/2) n ε freq t S (fee1106 (D:=D) (n:=last999 n) (fun _ => 1) α n) (X n)
  simp only at hloss
  rw [← Asymptotic.mk_const] at hloss
  filter_upwards [Asymptotic.mk_le.mp hloss η hη] with j hj
  dsimp only
  rw [eq]
  exact hj
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cascade1170
#print axioms Erdos366.Skeleton.Neutral.evaluated1170
#print axioms Erdos366.Skeleton.Neutral.both1170
#print axioms Erdos366.Skeleton.Neutral.frozenLoss1170
#print axioms Erdos366.Skeleton.Neutral.penaltyCharge1170
