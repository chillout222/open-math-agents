import OMAReductions.R_oeis_a127329_R1_H2_R1

-- Step oeis-a127329.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a127329.R1.H2.R1
-- Credit: @chillout222

namespace OMA.Proof_oeis_a127329_R1_H2_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private def noDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n < p * p then true else (n % p != 0) && noDiv n ps

private theorem smallPrimes_sorted : smallPrimes.Pairwise (· ≤ ·) := by decide

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  intro p hp
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private def isSmallComposite (x : ℕ) : Bool :=
  x < 2 || (x != 2 && x % 2 == 0) || (x != 3 && x % 3 == 0) || (x != 5 && x % 5 == 0) ||
  (x != 7 && x % 7 == 0) || (x != 11 && x % 11 == 0) || (x != 13 && x % 13 == 0)

set_option maxRecDepth 4000 in
private theorem smallPrimes_complete (p : ℕ) (hp : p.Prime) (hlt : p < 223) :
    p ∈ smallPrimes := by
  have h : ∀ x : Fin 223, isSmallComposite x.val = true ∨ x.val ∈ smallPrimes := by decide
  rcases h ⟨p, hlt⟩ with hc | hm
  · exfalso
    simp only [isSmallComposite, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hc
    have h2 := hp.two_le
    rcases hc with (((((h0 | ⟨h2n, h2d⟩) | ⟨h3n, h3d⟩) | ⟨h5n, h5d⟩) | ⟨h7n, h7d⟩) | ⟨h11n, h11d⟩) | ⟨h13n, h13d⟩
    · omega
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2d) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3d) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5d) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h7d) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h11d) with h | h <;> omega
    · rcases hp.eq_one_or_self_of_dvd 13 (Nat.dvd_of_mod_eq_zero h13d) with h | h <;> omega
  · exact hm

private theorem noDiv_sound (n : ℕ) : ∀ (L : List ℕ),
    L.Pairwise (· ≤ ·) → noDiv n L = true → ∀ p ∈ L, p * p ≤ n → ¬ p ∣ n
  | [], _, _, _, hp, _ => nomatch hp
  | a :: ps, hpw, hnd, p, hp, hpp => by
    simp only [noDiv] at hnd
    rw [List.pairwise_cons] at hpw
    rw [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · split at hnd
      · omega
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
        intro hdvd
        exact hnd.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · have hap : a ≤ p := hpw.1 p hmem
      have haa : a * a ≤ n := le_trans (Nat.mul_le_mul hap hap) hpp
      split at hnd
      · omega
      · simp only [Bool.and_eq_true] at hnd
        exact noDiv_sound n ps hpw.2 hnd.2 p hmem hpp

private theorem prime_of_noDiv (n : ℕ) (h2 : 2 ≤ n) (hlt : n < 49729)
    (hnd : noDiv n smallPrimes = true) : n.Prime := by
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa only [pow_two] using this
  have hmf_lt : n.minFac < 223 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := smallPrimes_complete n.minFac hmf_prime hmf_lt
  exact noDiv_sound n smallPrimes smallPrimes_sorted hnd n.minFac hmem hmf_sq (Nat.minFac_dvd n)

private inductive WTree
  | comp (a : ℕ)
  | wit (p : ℕ)
  | node (l r : WTree)

private abbrev C := WTree.comp
private abbrev P := WTree.wit
private abbrev N := WTree.node

private def WTree.check : WTree → ℕ → Option ℕ
  | .comp a, m =>
    let q := 6 * m + 5
    if 1 < a && a < q && q % a == 0 then some (m + 1) else none
  | .wit p, m =>
    let q := 6 * m + 5
    if p < q && smallPrimes.contains p && noDiv (2 * q - p) smallPrimes then some (m + 1) else none
  | .node l r, m =>
    match l.check m with
    | some m' => r.check m'
    | none => none

private theorem WTree.check_le : ∀ (t : WTree) (m m' : ℕ), t.check m = some m' → m ≤ m'
  | .comp a, m, m', h => by
    simp only [WTree.check] at h; split at h
    · injection h with h'; omega
    · cases h
  | .wit p, m, m', h => by
    simp only [WTree.check] at h; split at h
    · injection h with h'; omega
    · cases h
  | .node l r, m, m', h => by
    simp only [WTree.check] at h
    cases hl : l.check m with
    | none => rw [hl] at h; cases h
    | some mid =>
      rw [hl] at h
      exact le_trans (l.check_le m mid hl) (r.check_le mid m' h)

private theorem WTree.exists_of_check : ∀ (t : WTree) (m m' x : ℕ),
    t.check m = some m' → m ≤ x → x < m' → m' ≤ 4000 → (6 * x + 5).Prime →
    ∃ d : ℕ, 0 < d ∧ d < 6 * x + 5 ∧ (6 * x + 5 - d).Prime ∧ (6 * x + 5 + d).Prime
  | .comp a, m, m', x, h, hmx, hxm', _, hqp => by
    simp only [WTree.check] at h
    split at h
    · rename_i hcond
      injection h with hm'
      have hxm : x = m := by omega
      subst hxm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have hdvd : a ∣ 6 * x + 5 := Nat.dvd_of_mod_eq_zero hcond.2
      rcases hqp.eq_one_or_self_of_dvd a hdvd with ha | ha <;> omega
    · cases h
  | .wit p, m, m', x, h, hmx, hxm', hle4000, _ => by
    simp only [WTree.check] at h
    split at h
    · rename_i hcond
      injection h with hm'
      have hxm : x = m := by omega
      subst hxm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hcond
      have hp_prime : p.Prime := smallPrimes_prime p hcond.1.2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hpq : p < 6 * x + 5 := hcond.1.1
      have hr_prime : (2 * (6 * x + 5) - p).Prime :=
        prime_of_noDiv (2 * (6 * x + 5) - p) (by omega) (by omega) hcond.2
      refine ⟨6 * x + 5 - p, by omega, by omega, ?_, ?_⟩
      · rwa [show 6 * x + 5 - (6 * x + 5 - p) = p by omega]
      · rwa [show 6 * x + 5 + (6 * x + 5 - p) = 2 * (6 * x + 5) - p by omega]
    · cases h
  | .node l r, m, m', x, h, hmx, hxm', hle4000, hqp => by
    simp only [WTree.check] at h
    cases hl : l.check m with
    | none => rw [hl] at h; cases h
    | some mid =>
      rw [hl] at h
      have hmid_le : mid ≤ m' := r.check_le mid m' h
      by_cases hx : x < mid
      · exact l.exists_of_check m mid x hl hmx hx (le_trans hmid_le hle4000) hqp
      · exact r.exists_of_check mid m' x h (by omega) hxm' hle4000 hqp

private def t0 : WTree := N (N (N (N (N (N (N (P 3) (N (P 3) (P 3))) (N (P 3) (N (P 5) (C 5)))) (N (N (P 3) (N (P 5) (P 3))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (C 7) (N (P 3) (P 5))) (N (C 5) (N (P 3) (P 3)))) (N (N (P 3) (N (C 7) (C 5))) (N (N (P 5) (P 3)) (N (C 11) (P 5)))))) (N (N (N (N (C 5) (N (C 7) (P 3))) (N (P 29) (N (P 5) (C 5)))) (N (N (P 3) (N (P 5) (C 7))) (N (C 11) (N (C 5) (C 13))))) (N (N (N (P 5) (N (P 3) (P 11))) (N (C 5) (N (P 3) (P 5)))) (N (N (P 3) (N (P 17) (C 5))) (N (N (P 5) (C 7)) (N (P 17) (C 13))))))) (N (N (N (N (N (C 5) (N (P 3) (P 3))) (N (C 17) (N (C 7) (C 5)))) (N (N (C 11) (N (P 3) (P 5))) (N (P 17) (N (C 5) (C 7))))) (N (N (N (C 13) (N (P 5) (P 5))) (N (C 5) (N (P 5) (C 11)))) (N (N (C 7) (N (P 11) (C 5))) (N (N (P 3) (C 19)) (N (P 3) (P 11)))))) (N (N (N (N (C 5) (N (P 3) (P 5))) (N (C 11) (N (P 5) (C 5)))) (N (N (P 5) (N (C 7) (P 23))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (C 17) (N (C 13) (C 7))) (N (C 5) (N (C 19) (P 5)))) (N (N (P 3) (N (P 29) (C 5))) (N (N (C 7) (P 3)) (N (P 5) (P 5)))))))) (N (N (N (N (N (N (C 5) (N (C 13) (P 3))) (N (C 7) (N (C 17) (C 5)))) (N (N (P 3) (N (P 3) (P 3))) (N (P 11) (N (C 5) (C 11))))) (N (N (N (P 47) (N (P 5) (C 13))) (N (C 5) (N (P 3) (C 7)))) (N (N (C 23) (N (P 5) (C 5))) (N (N (C 17) (C 11)) (N (P 3) (C 7)))))) (N (N (N (N (C 5) (N (P 11) (C 13))) (N (P 3) (N (C 19) (C 5)))) (N (N (C 7) (N (P 11) (C 11))) (N (P 5) (N (C 5) (P 5))))) (N (N (N (P 17) (N (C 7) (P 11))) (N (C 5) (N (C 23) (P 5)))) (N (N (P 3) (N (C 11) (C 5))) (N (N (P 3) (P 41)) (N (C 19) (C 29))))))) (N (N (N (N (N (C 5) (N (P 11) (C 7))) (N (C 13) (N (P 11) (C 5)))) (N (N (P 3) (N (P 5) (P 5))) (N (C 7) (N (C 5) (P 11))))) (N (N (N (P 3) (N (P 17) (C 23))) (N (C 5) (N (C 7) (C 19)))) (N (N (P 23) (N (P 11) (C 5))) (N (N (P 23) (C 17)) (N (C 7) (P 11)))))) (N (N (N (N (C 5) (N (P 11) (C 11))) (N (C 29) (N (C 13) (C 5)))) (N (N (P 3) (N (P 41) (P 3))) (N (P 5) (N (C 5) (C 19))))) (N (N (N (C 7) (N (C 11) (C 17))) (N (C 5) (N (P 5) (C 13)))) (N (N (P 17) (N (C 7) (C 5))) (N (N (P 5) (P 3)) (N (P 3) (C 11))))))))
private theorem ok0 : t0.check 0 = some 200 := by decide

private def t1 : WTree := N (N (N (N (N (N (N (C 5) (N (C 7) (P 11))) (N (P 5) (N (P 11) (C 5)))) (N (N (C 17) (N (C 29) (C 7))) (N (P 41) (N (C 5) (C 31))))) (N (N (N (P 3) (N (P 17) (P 29))) (N (C 5) (N (P 11) (P 5)))) (N (N (C 13) (N (P 5) (C 5))) (N (N (C 11) (C 7)) (N (C 17) (C 19)))))) (N (N (N (N (C 5) (N (P 3) (P 3))) (N (P 5) (N (C 7) (C 5)))) (N (N (C 13) (N (C 11) (C 23))) (N (P 17) (N (C 5) (C 7))))) (N (N (N (P 3) (N (P 5) (P 17))) (N (C 5) (N (P 5) (C 31)))) (N (N (C 7) (N (C 13) (C 5))) (N (N (P 5) (P 3)) (N (P 17) (P 29))))))) (N (N (N (N (N (C 5) (N (P 3) (C 37))) (N (P 5) (N (C 11) (C 5)))) (N (N (C 23) (N (C 7) (P 17))) (N (P 29) (N (C 5) (P 5))))) (N (N (N (C 19) (N (P 3) (C 7))) (N (C 5) (N (P 11) (P 5)))) (N (N (P 5) (N (P 17) (C 5))) (N (N (C 7) (P 3)) (N (C 31) (C 17)))))) (N (N (N (N (C 5) (N (C 11) (P 3))) (N (C 7) (N (C 23) (C 5)))) (N (N (C 19) (N (P 3) (C 13))) (N (P 5) (N (C 5) (P 29))))) (N (N (N (C 11) (N (P 3) (C 37))) (N (C 5) (N (C 17) (C 7)))) (N (N (C 41) (N (C 29) (C 5))) (N (N (C 13) (P 3)) (N (C 11) (C 7)))))))) (N (N (N (N (N (N (C 5) (N (P 5) (C 23))) (N (P 3) (N (C 31) (C 5)))) (N (N (C 7) (N (P 3) (C 17))) (N (C 11) (N (C 5) (P 3))))) (N (N (N (P 53) (N (C 7) (P 11))) (N (C 5) (N (P 5) (P 11)))) (N (N (P 3) (N (C 19) (C 5))) (N (N (P 11) (C 13)) (N (C 29) (P 17)))))) (N (N (N (N (C 5) (N (C 37) (C 7))) (N (P 3) (N (P 11) (C 5)))) (N (N (C 11) (N (P 5) (P 3))) (N (C 7) (N (C 5) (C 43))))) (N (N (N (P 3) (N (C 19) (P 5))) (N (C 5) (N (C 7) (C 11)))) (N (N (P 47) (N (P 5) (C 5))) (N (N (P 3) (P 17)) (N (C 7) (P 41))))))) (N (N (N (N (N (C 5) (N (P 3) (C 29))) (N (C 11) (N (P 5) (C 5)))) (N (N (P 11) (N (C 19) (P 17))) (N (C 17) (N (C 5) (C 13))))) (N (N (N (C 7) (N (C 37) (C 11))) (N (C 5) (N (C 31) (P 5)))) (N (N (P 3) (N (C 7) (C 5))) (N (N (C 23) (P 11)) (N (P 3) (C 13)))))) (N (N (N (N (C 5) (N (C 7) (P 11))) (N (P 23) (N (C 43) (C 5)))) (N (N (C 29) (N (P 3) (C 7))) (N (P 71) (N (C 5) (C 11))))) (N (N (N (C 13) (N (P 3) (P 5))) (N (C 5) (N (P 11) (P 11)))) (N (N (C 17) (N (C 23) (C 5))) (N (N (P 3) (C 7)) (N (P 3) (P 5))))))))
private theorem ok1 : t1.check 200 = some 400 := by decide

private def t2 : WTree := N (N (N (N (N (N (N (C 5) (N (P 5) (P 3))) (N (P 29) (N (C 7) (C 5)))) (N (N (P 5) (N (P 5) (C 11))) (N (P 29) (N (C 5) (C 7))))) (N (N (N (P 3) (N (C 13) (C 19))) (N (C 5) (N (C 41) (C 23)))) (N (N (C 7) (N (C 11) (C 5))) (N (N (P 3) (C 43)) (N (P 5) (P 11)))))) (N (N (N (N (C 5) (N (C 13) (C 17))) (N (C 31) (N (P 5) (C 5)))) (N (N (P 3) (N (C 7) (C 19))) (N (P 29) (N (C 5) (P 5))))) (N (N (N (C 37) (N (P 5) (C 7))) (N (C 5) (N (C 11) (P 5)))) (N (N (P 3) (N (C 17) (C 5))) (N (N (C 7) (P 23)) (N (P 5) (P 5))))))) (N (N (N (N (N (C 5) (N (P 3) (C 11))) (N (C 7) (N (P 17) (C 5)))) (N (N (P 3) (N (C 41) (P 3))) (N (C 31) (N (C 5) (C 17))))) (N (N (N (P 23) (N (C 11) (P 5))) (N (C 5) (N (P 11) (C 7)))) (N (N (C 29) (N (P 47) (C 5))) (N (N (C 19) (P 5)) (N (P 3) (C 7)))))) (N (N (N (N (C 5) (N (P 5) (C 47))) (N (C 13) (N (P 17) (C 5)))) (N (N (C 7) (N (P 3) (P 5))) (N (P 5) (N (C 5) (C 23))))) (N (N (N (P 3) (N (C 7) (P 11))) (N (C 5) (N (C 13) (P 11)))) (N (N (P 3) (N (P 11) (C 5))) (N (N (C 11) (C 29)) (N (C 41) (P 11)))))))) (N (N (N (N (N (N (C 5) (N (P 11) (C 7))) (N (P 3) (N (C 13) (C 5)))) (N (N (P 3) (N (C 11) (C 43))) (N (C 7) (N (C 5) (C 37))))) (N (N (N (C 17) (N (P 3) (P 5))) (N (C 5) (N (C 7) (C 13)))) (N (N (C 11) (N (P 17) (C 5))) (N (N (C 31) (P 3)) (N (C 7) (C 47)))))) (N (N (N (N (C 5) (N (C 29) (P 5))) (N (C 19) (N (C 11) (C 5)))) (N (N (P 3) (N (C 23) (P 17))) (N (P 29) (N (C 5) (P 53))))) (N (N (N (C 7) (N (C 53) (C 41))) (N (C 5) (N (P 11) (P 23)))) (N (N (C 13) (N (C 7) (C 5))) (N (N (C 17) (C 19)) (N (C 37) (P 17))))))) (N (N (N (N (N (C 5) (N (C 7) (C 31))) (N (P 47) (N (P 5) (C 5)))) (N (N (C 13) (N (P 3) (C 7))) (N (P 17) (N (C 5) (P 5))))) (N (N (N (C 11) (N (C 17) (P 17))) (N (C 5) (N (C 19) (P 11)))) (N (N (P 3) (N (C 13) (C 5))) (N (N (C 47) (C 7)) (N (C 11) (P 29)))))) (N (N (N (N (C 5) (N (P 5) (P 17))) (N (C 23) (N (C 7) (C 5)))) (N (N (P 5) (N (C 13) (C 31))) (N (C 11) (N (C 5) (C 7))))) (N (N (N (P 11) (N (P 23) (P 59))) (N (C 5) (N (C 53) (P 5)))) (N (N (C 7) (N (C 43) (C 5))) (N (N (P 3) (C 17)) (N (P 59) (C 59))))))))
private theorem ok2 : t2.check 400 = some 600 := by decide

private def t3 : WTree := N (N (N (N (N (N (N (C 5) (N (C 23) (P 5))) (N (P 3) (N (C 19) (C 5)))) (N (N (C 11) (N (C 7) (C 13))) (N (P 11) (N (C 5) (P 11))))) (N (N (N (P 3) (N (C 29) (C 7))) (N (C 5) (N (P 53) (C 11)))) (N (N (C 47) (N (P 5) (C 5))) (N (N (C 7) (C 37)) (N (C 19) (C 23)))))) (N (N (N (N (C 5) (N (P 5) (P 5))) (N (C 7) (N (P 11) (C 5)))) (N (N (C 17) (N (P 3) (P 3))) (N (C 13) (N (C 5) (P 3))))) (N (N (N (C 43) (N (P 17) (C 11))) (N (C 5) (N (P 3) (C 7)))) (N (N (P 3) (N (C 53) (C 5))) (N (N (P 3) (C 13)) (N (C 17) (C 7))))))) (N (N (N (N (N (C 5) (N (P 5) (P 5))) (N (P 5) (N (P 5) (C 5)))) (N (N (C 7) (N (P 11) (C 59))) (N (C 37) (N (C 5) (C 11))))) (N (N (N (C 41) (N (C 7) (P 29))) (N (C 5) (N (P 53) (P 3)))) (N (N (P 17) (N (P 29) (C 5))) (N (N (C 29) (C 11)) (N (C 13) (P 5)))))) (N (N (N (N (C 5) (N (C 31) (C 7))) (N (P 23) (N (P 11) (C 5)))) (N (N (P 3) (N (C 17) (C 11))) (N (C 7) (N (C 5) (C 13))))) (N (N (N (P 11) (N (P 3) (P 5))) (N (C 5) (N (C 7) (P 3)))) (N (N (C 23) (N (C 11) (C 5))) (N (N (C 37) (C 53)) (N (C 7) (C 13)))))))) (N (N (N (N (N (N (C 5) (N (P 3) (P 3))) (N (C 41) (N (P 11) (C 5)))) (N (N (P 53) (N (C 31) (P 5))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (C 7) (N (P 3) (P 5))) (N (C 5) (N (C 11) (C 59)))) (N (N (C 19) (N (C 7) (C 5))) (N (N (C 61) (P 5)) (N (C 43) (P 5)))))) (N (N (N (N (C 5) (N (C 7) (C 11))) (N (P 5) (N (C 29) (C 5)))) (N (N (P 3) (N (P 11) (C 7))) (N (P 11) (N (C 5) (P 3))))) (N (N (N (C 19) (N (C 11) (C 23))) (N (C 5) (N (P 41) (P 47)))) (N (N (P 3) (N (C 41) (C 5))) (N (N (P 11) (C 7)) (N (P 17) (C 11))))))) (N (N (N (N (N (C 5) (N (C 13) (P 5))) (N (P 3) (N (C 7) (C 5)))) (N (N (C 19) (N (P 3) (C 29))) (N (C 47) (N (C 5) (C 7))))) (N (N (N (C 23) (N (P 5) (C 13))) (N (C 5) (N (C 43) (C 17)))) (N (N (C 7) (N (C 31) (C 5))) (N (N (C 11) (P 17)) (N (P 3) (P 5)))))) (N (N (N (N (C 5) (N (C 59) (C 13))) (N (P 3) (N (P 17) (C 5)))) (N (N (P 5) (N (C 7) (P 3))) (N (C 17) (N (C 5) (P 3))))) (N (N (N (C 29) (N (P 3) (C 7))) (N (C 5) (N (P 5) (C 67)))) (N (N (C 11) (N (C 19) (C 5))) (N (N (C 7) (P 23)) (N (P 47) (P 11))))))))
private theorem ok3 : t3.check 600 = some 800 := by decide

private def t4 : WTree := N (N (N (N (N (N (N (C 5) (N (C 17) (P 3))) (N (C 7) (N (C 11) (C 5)))) (N (N (C 47) (N (C 37) (C 23))) (N (C 43) (N (C 5) (P 3))))) (N (N (N (P 5) (N (C 19) (P 11))) (N (C 5) (N (C 13) (C 7)))) (N (N (C 17) (N (P 5) (C 5))) (N (N (P 3) (P 3)) (N (P 3) (C 7)))))) (N (N (N (N (C 5) (N (C 11) (P 3))) (N (P 5) (N (C 13) (C 5)))) (N (N (C 7) (N (C 19) (P 83))) (N (P 11) (N (C 5) (P 3))))) (N (N (N (C 11) (N (C 7) (P 11))) (N (C 5) (N (P 3) (C 13)))) (N (N (C 61) (N (C 37) (C 5))) (N (N (P 3) (P 5)) (N (C 11) (P 5))))))) (N (N (N (N (N (C 5) (N (C 19) (C 7))) (N (C 47) (N (C 23) (C 5)))) (N (N (C 53) (N (P 5) (P 3))) (N (C 7) (N (C 5) (P 5))))) (N (N (N (C 31) (N (C 71) (P 41))) (N (C 5) (N (C 7) (C 41)))) (N (N (C 13) (N (C 17) (C 5))) (N (N (P 3) (P 11)) (N (C 7) (C 29)))))) (N (N (N (N (C 5) (N (P 23) (C 23))) (N (P 17) (N (P 29) (C 5)))) (N (N (C 11) (N (P 5) (P 5))) (N (P 5) (N (C 5) (C 17))))) (N (N (N (C 7) (N (P 3) (C 19))) (N (C 5) (N (P 11) (C 11)))) (N (N (C 31) (N (C 7) (C 5))) (N (N (P 23) (P 3)) (N (P 5) (P 17)))))))) (N (N (N (N (N (N (C 5) (N (C 7) (P 3))) (N (C 11) (N (C 61) (C 5)))) (N (N (P 23) (N (C 13) (C 7))) (N (C 53) (N (C 5) (P 3))))) (N (N (N (P 5) (N (P 17) (C 11))) (N (C 5) (N (P 23) (P 11)))) (N (N (C 37) (N (P 11) (C 5))) (N (N (P 3) (C 7)) (N (C 23) (C 31)))))) (N (N (N (N (C 5) (N (C 67) (C 19))) (N (P 29) (N (C 7) (C 5)))) (N (N (P 5) (N (C 29) (C 13))) (N (C 71) (N (C 5) (C 7))))) (N (N (N (C 17) (N (C 43) (P 5))) (N (C 5) (N (P 3) (P 3)))) (N (N (C 7) (N (P 17) (C 5))) (N (N (C 13) (C 11)) (N (P 3) (C 41))))))) (N (N (N (N (N (C 5) (N (P 11) (P 11))) (N (C 59) (N (C 17) (C 5)))) (N (N (P 11) (N (C 7) (C 11))) (N (C 13) (N (C 5) (C 29))))) (N (N (N (C 53) (N (P 17) (C 7))) (N (C 5) (N (P 5) (P 17)))) (N (N (P 5) (N (C 11) (C 5))) (N (N (C 7) (C 13)) (N (P 5) (P 17)))))) (N (N (N (N (C 5) (N (P 3) (P 3))) (N (C 7) (N (P 41) (C 5)))) (N (N (C 43) (N (P 5) (P 5))) (N (C 19) (N (C 5) (C 31))))) (N (N (N (P 23) (N (C 17) (P 11))) (N (C 5) (N (C 11) (C 7)))) (N (N (C 67) (N (C 47) (C 5))) (N (N (P 3) (P 3)) (N (C 13) (C 7))))))))
private theorem ok4 : t4.check 800 = some 1000 := by decide

private def t5 : WTree := N (N (N (N (N (N (N (C 5) (N (P 11) (C 11))) (N (C 19) (N (P 17) (C 5)))) (N (N (C 7) (N (P 23) (P 5))) (N (C 73) (N (C 5) (C 13))))) (N (N (N (C 59) (N (C 7) (P 17))) (N (C 5) (N (P 5) (C 31)))) (N (N (P 23) (N (C 29) (C 5))) (N (N (P 11) (C 17)) (N (P 5) (C 11)))))) (N (N (N (N (C 5) (N (C 61) (C 7))) (N (P 3) (N (C 37) (C 5)))) (N (N (C 41) (N (P 3) (P 5))) (N (C 7) (N (C 5) (P 5))))) (N (N (N (C 13) (N (C 23) (C 17))) (N (C 5) (N (C 7) (P 3)))) (N (N (P 23) (N (P 11) (C 5))) (N (N (C 11) (P 5)) (N (C 7) (P 29))))))) (N (N (N (N (N (C 5) (N (P 3) (P 23))) (N (P 5) (N (P 5) (C 5)))) (N (N (C 17) (N (C 11) (P 3))) (N (P 5) (N (C 5) (C 23))))) (N (N (N (C 7) (N (C 13) (P 89))) (N (C 5) (N (C 37) (C 43)))) (N (N (C 11) (N (C 7) (C 5))) (N (N (C 59) (C 41)) (N (C 17) (P 5)))))) (N (N (N (N (C 5) (N (C 7) (C 29))) (N (P 5) (N (C 11) (C 5)))) (N (N (P 3) (N (C 73) (C 7))) (N (C 23) (N (C 5) (P 5))))) (N (N (N (C 61) (N (C 47) (C 13))) (N (C 5) (N (P 3) (C 79)))) (N (N (P 5) (N (P 11) (C 5))) (N (N (P 3) (C 7)) (N (C 19) (P 11)))))))) (N (N (N (N (N (N (C 5) (N (C 11) (C 13))) (N (C 37) (N (C 7) (C 5)))) (N (N (C 29) (N (C 17) (P 47))) (N (P 5) (N (C 5) (C 7))))) (N (N (N (C 11) (N (C 41) (P 11))) (N (C 5) (N (P 3) (C 19)))) (N (N (C 7) (N (P 17) (C 5))) (N (N (C 53) (P 5)) (N (C 11) (C 17)))))) (N (N (N (N (C 5) (N (P 23) (C 67))) (N (C 13) (N (P 5) (C 5)))) (N (N (P 5) (N (C 7) (P 29))) (N (C 11) (N (C 5) (C 19))))) (N (N (N (P 5) (N (P 17) (C 7))) (N (C 5) (N (C 13) (P 3)))) (N (N (P 3) (N (P 17) (C 5))) (N (N (C 7) (C 71)) (N (C 61) (P 17))))))) (N (N (N (N (N (C 5) (N (P 23) (P 3))) (N (C 7) (N (C 13) (C 5)))) (N (N (C 11) (N (P 11) (C 17))) (N (P 5) (N (C 5) (P 11))))) (N (N (N (P 23) (N (P 3) (C 29))) (N (C 5) (N (P 3) (C 7)))) (N (N (P 17) (N (P 5) (C 5))) (N (N (C 79) (C 31)) (N (P 3) (C 7)))))) (N (N (N (N (C 5) (N (C 23) (C 37))) (N (C 11) (N (P 5) (C 5)))) (N (N (C 7) (N (C 47) (P 29))) (N (P 11) (N (C 5) (P 83))))) (N (N (N (P 3) (N (C 7) (C 11))) (N (C 5) (N (P 53) (C 17)))) (N (N (C 13) (N (C 67) (C 5))) (N (N (C 43) (P 5)) (N (P 17) (C 23))))))))
private theorem ok5 : t5.check 1000 = some 1200 := by decide

private def t6 : WTree := N (N (N (N (N (N (N (C 5) (N (P 3) (C 7))) (N (C 31) (N (P 11) (C 5)))) (N (N (C 13) (N (P 5) (P 3))) (N (C 7) (N (C 5) (C 11))))) (N (N (N (C 19) (N (P 3) (C 37))) (N (C 5) (N (C 7) (P 23)))) (N (N (C 71) (N (C 13) (C 5))) (N (N (P 5) (C 11)) (N (C 7) (P 29)))))) (N (N (N (N (C 5) (N (C 17) (C 53))) (N (C 73) (N (C 47) (C 5)))) (N (N (C 19) (N (C 13) (C 11))) (N (C 31) (N (C 5) (C 41))))) (N (N (N (C 7) (N (P 23) (C 43))) (N (C 5) (N (P 5) (P 17)))) (N (N (C 17) (N (C 7) (C 5))) (N (N (P 5) (P 5)) (N (C 59) (P 29))))))) (N (N (N (N (N (C 5) (N (C 7) (P 3))) (N (P 29) (N (P 5) (C 5)))) (N (N (P 5) (N (P 3) (C 7))) (N (P 11) (N (C 5) (C 67))))) (N (N (N (P 5) (N (P 5) (P 5))) (N (C 5) (N (C 11) (P 41)))) (N (N (C 23) (N (C 19) (C 5))) (N (N (C 13) (C 7)) (N (P 17) (P 11)))))) (N (N (N (N (C 5) (N (C 47) (C 11))) (N (P 17) (N (C 7) (C 5)))) (N (N (P 5) (N (C 43) (P 5))) (N (C 13) (N (C 5) (C 7))))) (N (N (N (P 3) (N (C 11) (C 71))) (N (C 5) (N (C 23) (P 3)))) (N (N (C 7) (N (C 17) (C 5))) (N (N (C 31) (C 13)) (N (P 3) (C 11)))))))) (N (N (N (N (N (N (C 5) (N (C 73) (P 5))) (N (P 3) (N (P 11) (C 5)))) (N (N (P 3) (N (C 7) (P 23))) (N (C 29) (N (C 5) (C 17))))) (N (N (N (P 5) (N (P 5) (C 7))) (N (C 5) (N (P 5) (P 5)))) (N (N (C 41) (N (P 29) (C 5))) (N (N (C 7) (P 71)) (N (C 13) (P 11)))))) (N (N (N (N (C 5) (N (C 19) (C 31))) (N (C 7) (N (C 79) (C 5)))) (N (N (C 61) (N (C 11) (C 53))) (N (P 11) (N (C 5) (C 13))))) (N (N (N (C 23) (N (C 29) (P 5))) (N (C 5) (N (C 83) (C 7)))) (N (N (C 11) (N (P 11) (C 5))) (N (N (P 23) (P 47)) (N (P 3) (C 7))))))) (N (N (N (N (N (C 5) (N (P 5) (P 3))) (N (P 17) (N (C 11) (C 5)))) (N (N (C 7) (N (P 41) (C 31))) (N (C 41) (N (C 5) (P 3))))) (N (N (N (C 13) (N (C 7) (C 19))) (N (C 5) (N (C 59) (C 29)))) (N (N (C 43) (N (P 5) (C 5))) (N (N (P 11) (P 23)) (N (P 5) (C 73)))))) (N (N (N (N (C 5) (N (C 11) (C 7))) (N (P 17) (N (C 17) (C 5)))) (N (N (P 29) (N (P 41) (C 19))) (N (C 7) (N (C 5) (C 53))))) (N (N (N (C 11) (N (C 13) (C 31))) (N (C 5) (N (C 7) (C 61)))) (N (N (P 23) (N (P 47) (C 5))) (N (N (C 17) (P 11)) (N (C 7) (C 37))))))))
private theorem ok6 : t6.check 1200 = some 1400 := by decide

private def t7 : WTree := N (N (N (N (N (N (N (C 5) (N (C 13) (C 19))) (N (P 3) (N (P 29) (C 5)))) (N (N (C 23) (N (P 5) (C 79))) (N (C 11) (N (C 5) (C 43))))) (N (N (N (C 7) (N (C 17) (C 13))) (N (C 5) (N (P 23) (C 47)))) (N (N (P 5) (N (C 7) (C 5))) (N (N (C 19) (P 41)) (N (P 53) (C 83)))))) (N (N (N (N (C 5) (N (C 7) (C 13))) (N (P 23) (N (C 23) (C 5)))) (N (N (C 11) (N (P 3) (C 7))) (N (P 11) (N (C 5) (C 37))))) (N (N (N (P 23) (N (C 89) (C 53))) (N (C 5) (N (C 41) (C 11)))) (N (N (P 5) (N (P 5) (C 5))) (N (N (P 3) (C 7)) (N (P 3) (P 5))))))) (N (N (N (N (N (C 5) (N (C 31) (C 23))) (N (C 11) (N (C 7) (C 5)))) (N (N (P 5) (N (P 3) (P 17))) (N (C 19) (N (C 5) (C 7))))) (N (N (N (C 67) (N (P 47) (C 11))) (N (C 5) (N (C 13) (P 5)))) (N (N (C 7) (N (P 11) (C 5))) (N (N (P 3) (P 5)) (N (C 37) (P 17)))))) (N (N (N (N (C 5) (N (P 41) (P 5))) (N (C 19) (N (C 13) (C 5)))) (N (N (C 17) (N (C 7) (C 29))) (N (C 59) (N (C 5) (C 11))))) (N (N (N (C 79) (N (P 3) (C 7))) (N (C 5) (N (P 11) (C 13)))) (N (N (P 3) (N (P 17) (C 5))) (N (N (C 7) (C 11)) (N (C 17) (P 11)))))))) (N (N (N (N (N (N (C 5) (N (P 41) (C 71))) (N (C 7) (N (P 11) (C 5)))) (N (N (P 5) (N (C 83) (C 11))) (N (P 29) (N (C 5) (C 47))))) (N (N (N (C 29) (N (C 31) (C 61))) (N (C 5) (N (C 19) (C 7)))) (N (N (C 13) (N (C 11) (C 5))) (N (N (C 23) (P 5)) (N (C 41) (C 7)))))) (N (N (N (N (C 5) (N (P 11) (C 89))) (N (P 5) (N (C 67) (C 5)))) (N (N (C 7) (N (C 17) (P 5))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (P 3) (N (C 7) (P 17))) (N (C 5) (N (C 11) (P 11)))) (N (N (C 59) (N (C 13) (C 5))) (N (N (P 23) (C 37)) (N (P 3) (C 17))))))) (N (N (N (N (N (C 5) (N (P 5) (C 7))) (N (P 29) (N (C 19) (C 5)))) (N (N (P 3) (N (C 13) (C 47))) (N (C 7) (N (C 5) (P 11))))) (N (N (N (P 5) (N (C 11) (C 41))) (N (C 5) (N (C 7) (C 23)))) (N (N (P 23) (N (P 41) (C 5))) (N (N (P 3) (P 5)) (N (C 7) (C 11)))))) (N (N (N (N (C 5) (N (P 3) (P 17))) (N (P 29) (N (P 11) (C 5)))) (N (N (P 3) (N (P 47) (C 13))) (N (C 37) (N (C 5) (P 5))))) (N (N (N (C 7) (N (P 29) (P 5))) (N (C 5) (N (P 23) (C 19)))) (N (N (C 73) (N (C 7) (C 5))) (N (N (C 11) (P 11)) (N (C 53) (C 29))))))))
private theorem ok7 : t7.check 1400 = some 1600 := by decide

private def t8 : WTree := N (N (N (N (N (N (N (C 5) (N (C 7) (C 59))) (N (P 83) (N (P 47) (C 5)))) (N (N (C 31) (N (C 11) (C 7))) (N (C 13) (N (C 5) (C 19))))) (N (N (N (P 53) (N (C 23) (P 5))) (N (C 5) (N (C 89) (C 17)))) (N (N (C 11) (N (P 5) (C 5))) (N (N (C 37) (C 7)) (N (P 3) (P 29)))))) (N (N (N (N (C 5) (N (C 43) (P 3))) (N (C 29) (N (C 7) (C 5)))) (N (N (P 5) (N (C 97) (P 3))) (N (C 17) (N (C 5) (C 7))))) (N (N (N (C 31) (N (P 5) (P 17))) (N (C 5) (N (P 3) (P 5)))) (N (N (C 7) (N (C 71) (C 5))) (N (N (C 41) (P 11)) (N (C 13) (C 19))))))) (N (N (N (N (N (C 5) (N (C 11) (C 47))) (N (P 3) (N (P 5) (C 5)))) (N (N (P 29) (N (C 7) (C 37))) (N (C 23) (N (C 5) (C 13))))) (N (N (N (C 11) (N (C 67) (C 7))) (N (C 5) (N (C 73) (P 3)))) (N (N (C 17) (N (C 43) (C 5))) (N (N (C 7) (P 3)) (N (C 11) (C 13)))))) (N (N (N (N (C 5) (N (P 5) (P 5))) (N (C 7) (N (P 11) (C 5)))) (N (N (P 5) (N (C 23) (P 5))) (N (C 11) (N (C 5) (C 29))))) (N (N (N (C 13) (N (P 5) (P 17))) (N (C 5) (N (P 5) (C 7)))) (N (N (P 3) (N (P 5) (C 5))) (N (N (P 3) (C 61)) (N (P 17) (C 7)))))))) (N (N (N (N (N (N (C 5) (N (P 11) (C 17))) (N (P 3) (N (C 53) (C 5)))) (N (N (C 7) (N (P 11) (P 23))) (N (P 11) (N (C 5) (P 59))))) (N (N (N (C 43) (N (C 7) (P 29))) (N (C 5) (N (P 3) (C 11)))) (N (N (P 83) (N (C 17) (C 5))) (N (N (P 23) (P 11)) (N (P 5) (C 79)))))) (N (N (N (N (C 5) (N (C 13) (C 7))) (N (C 11) (N (C 97) (C 5)))) (N (N (P 11) (N (C 37) (C 101))) (N (C 7) (N (C 5) (C 17))))) (N (N (N (P 5) (N (P 17) (C 11))) (N (C 5) (N (C 7) (P 11)))) (N (N (P 5) (N (C 19) (C 5))) (N (N (C 47) (P 11)) (N (C 7) (P 17))))))) (N (N (N (N (N (C 5) (N (C 23) (C 13))) (N (C 17) (N (P 41) (C 5)))) (N (N (C 83) (N (C 53) (C 61))) (N (P 11) (N (C 5) (C 11))))) (N (N (N (C 7) (N (C 19) (P 29))) (N (C 5) (N (P 11) (P 3)))) (N (N (P 5) (N (C 7) (C 5))) (N (N (P 41) (C 11)) (N (C 29) (C 23)))))) (N (N (N (N (C 5) (N (C 7) (P 11))) (N (C 13) (N (C 59) (C 5)))) (N (N (P 3) (N (C 19) (C 7))) (N (P 11) (N (C 5) (C 71))))) (N (N (N (C 17) (N (P 47) (P 11))) (N (C 5) (N (C 13) (C 31)))) (N (N (C 47) (N (C 11) (C 5))) (N (N (P 3) (C 7)) (N (C 43) (P 11))))))))
private theorem ok8 : t8.check 1600 = some 1800 := by decide

private def t9 : WTree := N (N (N (N (N (N (N (C 5) (N (C 19) (C 29))) (N (C 79) (N (C 7) (C 5)))) (N (N (C 37) (N (P 11) (P 5))) (N (P 5) (N (C 5) (C 7))))) (N (N (N (C 73) (N (P 29) (P 5))) (N (C 5) (N (C 11) (C 13)))) (N (N (C 7) (N (C 61) (C 5))) (N (N (C 17) (P 3)) (N (C 31) (P 5)))))) (N (N (N (N (C 5) (N (C 97) (C 11))) (N (P 3) (N (P 29) (C 5)))) (N (N (C 29) (N (C 7) (P 3))) (N (C 101) (N (C 5) (C 103))))) (N (N (N (P 3) (N (C 11) (C 7))) (N (C 5) (N (C 43) (P 3)))) (N (N (C 13) (N (P 5) (C 5))) (N (N (C 7) (P 3)) (N (P 29) (C 11))))))) (N (N (N (N (N (C 5) (N (C 41) (P 5))) (N (C 7) (N (C 31) (C 5)))) (N (N (C 13) (N (C 71) (C 19))) (N (P 11) (N (C 5) (P 59))))) (N (N (N (P 5) (N (C 53) (C 67))) (N (C 5) (N (C 23) (C 7)))) (N (N (P 17) (N (C 13) (C 5))) (N (N (C 11) (C 17)) (N (P 3) (C 7)))))) (N (N (N (N (C 5) (N (P 11) (C 19))) (N (P 3) (N (P 17) (C 5)))) (N (N (C 7) (N (C 11) (C 89))) (N (C 43) (N (C 5) (P 3))))) (N (N (N (C 47) (N (C 7) (C 17))) (N (C 5) (N (P 3) (C 41)))) (N (N (C 11) (N (P 11) (C 5))) (N (N (C 19) (C 59)) (N (P 3) (P 11)))))))) (N (N (N (N (N (N (C 5) (N (P 5) (C 7))) (N (P 29) (N (C 11) (C 5)))) (N (N (C 17) (N (P 17) (C 13))) (N (C 7) (N (C 5) (P 5))))) (N (N (N (C 23) (N (P 3) (P 5))) (N (C 5) (N (C 7) (C 37)))) (N (N (C 29) (N (P 11) (C 5))) (N (N (C 13) (C 83)) (N (C 7) (P 11)))))) (N (N (N (N (C 5) (N (C 11) (C 43))) (N (C 71) (N (P 41) (C 5)))) (N (N (C 67) (N (P 5) (C 41))) (N (C 13) (N (C 5) (P 41))))) (N (N (N (C 7) (N (P 107) (C 103))) (N (C 5) (N (C 61) (P 3)))) (N (N (C 107) (N (C 7) (C 5))) (N (N (P 5) (C 13)) (N (C 11) (P 29))))))) (N (N (N (N (N (C 5) (N (C 7) (P 3))) (N (C 19) (N (C 37) (C 5)))) (N (N (C 59) (N (C 17) (C 7))) (N (C 11) (N (C 5) (C 79))))) (N (N (N (P 5) (N (P 3) (P 11))) (N (C 5) (N (P 3) (P 5)))) (N (N (P 3) (N (C 53) (C 5))) (N (N (P 29) (C 7)) (N (C 13) (C 17)))))) (N (N (N (N (C 5) (N (C 29) (P 47))) (N (C 31) (N (C 7) (C 5)))) (N (N (C 11) (N (P 5) (P 5))) (N (P 5) (N (C 5) (C 7))))) (N (N (N (P 23) (N (P 47) (P 5))) (N (C 5) (N (C 17) (C 11)))) (N (N (C 7) (N (P 29) (C 5))) (N (N (P 5) (P 3)) (N (C 67) (C 13))))))))
private theorem ok9 : t9.check 1800 = some 2000 := by decide

private def t10 : WTree := N (N (N (N (N (N (N (C 5) (N (P 3) (C 61))) (N (C 11) (N (C 23) (C 5)))) (N (N (P 5) (N (C 7) (C 17))) (N (C 31) (N (C 5) (P 5))))) (N (N (N (C 13) (N (C 43) (C 7))) (N (C 5) (N (P 5) (P 11)))) (N (N (P 3) (N (P 41) (C 5))) (N (N (C 7) (C 53)) (N (P 5) (P 17)))))) (N (N (N (N (C 5) (N (P 5) (C 23))) (N (C 7) (N (C 19) (C 5)))) (N (N (C 73) (N (P 3) (P 47))) (N (C 29) (N (C 5) (C 11))))) (N (N (N (P 11) (N (C 13) (P 5))) (N (C 5) (N (P 3) (C 7)))) (N (N (P 17) (N (P 5) (C 5))) (N (N (P 11) (C 11)) (N (C 19) (C 7))))))) (N (N (N (N (N (C 5) (N (C 13) (C 109))) (N (P 23) (N (P 47) (C 5)))) (N (N (C 7) (N (P 3) (C 11))) (N (C 17) (N (C 5) (C 89))))) (N (N (N (P 5) (N (C 7) (C 13))) (N (C 5) (N (P 3) (C 19)))) (N (N (P 5) (N (C 11) (C 5))) (N (N (C 31) (P 23)) (N (C 23) (C 59)))))) (N (N (N (N (C 5) (N (C 17) (C 7))) (N (P 3) (N (P 5) (C 5)))) (N (N (P 3) (N (P 5) (P 17))) (N (C 7) (N (C 5) (C 19))))) (N (N (N (P 17) (N (C 83) (P 5))) (N (C 5) (N (C 7) (C 29)))) (N (N (C 17) (N (P 11) (C 5))) (N (N (C 23) (C 41)) (N (C 7) (C 43)))))))) (N (N (N (N (N (N (C 5) (N (P 3) (C 11))) (N (C 13) (N (C 73) (C 5)))) (N (N (P 29) (N (P 41) (P 3))) (N (P 11) (N (C 5) (P 3))))) (N (N (N (C 7) (N (C 11) (P 5))) (N (C 5) (N (C 13) (C 97)))) (N (N (P 3) (N (C 7) (C 5))) (N (N (C 29) (C 47)) (N (P 17) (C 11)))))) (N (N (N (N (C 5) (N (C 7) (C 17))) (N (C 53) (N (C 13) (C 5)))) (N (N (P 3) (N (C 67) (C 7))) (N (P 17) (N (C 5) (P 3))))) (N (N (N (C 101) (N (C 41) (C 37))) (N (C 5) (N (C 71) (C 13)))) (N (N (C 19) (N (C 17) (C 5))) (N (N (C 11) (C 7)) (N (P 23) (P 5))))))) (N (N (N (N (N (C 5) (N (P 3) (P 41))) (N (P 5) (N (C 7) (C 5)))) (N (N (P 41) (N (C 11) (P 3))) (N (P 5) (N (C 5) (C 7))))) (N (N (N (C 19) (N (P 23) (C 31))) (N (C 5) (N (P 3) (P 11)))) (N (N (C 7) (N (C 47) (C 5))) (N (N (C 83) (P 53)) (N (P 3) (P 101)))))) (N (N (N (N (C 5) (N (C 37) (C 73))) (N (C 17) (N (C 11) (C 5)))) (N (N (C 13) (N (C 7) (P 3))) (N (P 29) (N (C 5) (P 5))))) (N (N (N (P 3) (N (C 23) (C 7))) (N (C 5) (N (P 5) (C 59)))) (N (N (P 5) (N (C 13) (C 5))) (N (N (C 7) (P 3)) (N (C 79) (C 67))))))))
private theorem ok10 : t10.check 2000 = some 2200 := by decide

private def t11 : WTree := N (N (N (N (N (N (N (C 5) (N (C 11) (P 3))) (N (C 7) (N (P 41) (C 5)))) (N (N (P 3) (N (C 13) (C 29))) (N (P 5) (N (C 5) (C 23))))) (N (N (N (C 11) (N (C 37) (C 97))) (N (C 5) (N (C 47) (C 7)))) (N (N (P 29) (N (C 19) (C 5))) (N (N (P 29) (P 5)) (N (C 11) (C 7)))))) (N (N (N (N (C 5) (N (C 31) (P 3))) (N (C 43) (N (C 17) (C 5)))) (N (N (C 7) (N (P 11) (C 13))) (N (C 11) (N (C 5) (P 3))))) (N (N (N (C 29) (N (C 7) (C 89))) (N (C 5) (N (P 11) (P 11)))) (N (N (P 5) (N (P 11) (C 5))) (N (N (C 13) (P 23)) (N (C 103) (P 5))))))) (N (N (N (N (N (C 5) (N (C 59) (C 7))) (N (P 3) (N (C 83) (C 5)))) (N (N (C 11) (N (C 19) (P 3))) (N (C 7) (N (C 5) (C 41))))) (N (N (N (P 11) (N (C 17) (C 107))) (N (C 5) (N (C 7) (C 11)))) (N (N (P 29) (N (P 41) (C 5))) (N (N (C 43) (C 13)) (N (C 7) (P 17)))))) (N (N (N (N (C 5) (N (C 19) (C 79))) (N (C 11) (N (P 29) (C 5)))) (N (N (P 53) (N (P 113) (C 71))) (N (P 11) (N (C 5) (P 5))))) (N (N (N (C 7) (N (C 31) (C 11))) (N (C 5) (N (P 23) (P 5)))) (N (N (P 17) (N (C 7) (C 5))) (N (N (P 11) (C 17)) (N (C 13) (P 17)))))))) (N (N (N (N (N (N (C 5) (N (C 7) (C 41))) (N (C 23) (N (P 5) (C 5)))) (N (N (P 29) (N (C 61) (C 7))) (N (P 17) (N (C 5) (C 11))))) (N (N (N (P 3) (N (P 3) (C 17))) (N (C 5) (N (P 3) (P 5)))) (N (N (P 3) (N (C 31) (C 5))) (N (N (P 11) (C 7)) (N (C 73) (C 13)))))) (N (N (N (N (C 5) (N (C 23) (P 17))) (N (C 89) (N (C 7) (C 5)))) (N (N (C 17) (N (P 11) (C 11))) (N (P 17) (N (C 5) (C 7))))) (N (N (N (C 13) (N (P 47) (C 101))) (N (C 5) (N (P 3) (P 3)))) (N (N (C 7) (N (C 11) (C 5))) (N (N (P 11) (P 11)) (N (C 17) (C 23))))))) (N (N (N (N (N (C 5) (N (C 103) (C 19))) (N (C 29) (N (C 71) (C 5)))) (N (N (C 79) (N (C 7) (P 17))) (N (P 11) (N (C 5) (C 37))))) (N (N (N (P 3) (N (C 13) (C 7))) (N (C 5) (N (C 11) (P 3)))) (N (N (C 61) (N (C 59) (C 5))) (N (N (C 7) (C 23)) (N (P 23) (P 5)))))) (N (N (N (N (C 5) (N (C 13) (C 11))) (N (C 7) (N (C 109) (C 5)))) (N (N (C 31) (N (C 17) (P 3))) (N (C 41) (N (C 5) (P 11))))) (N (N (N (P 5) (N (C 11) (C 13))) (N (C 5) (N (C 113) (C 7)))) (N (N (C 53) (N (P 41) (C 5))) (N (N (C 73) (P 3)) (N (C 37) (C 7))))))))
private theorem ok11 : t11.check 2200 = some 2400 := by decide

private def t12 : WTree := N (N (N (N (N (N (N (C 5) (N (P 5) (C 13))) (N (P 3) (N (C 47) (C 5)))) (N (N (C 7) (N (P 23) (C 97))) (N (C 19) (N (C 5) (C 29))))) (N (N (N (C 31) (N (C 7) (P 17))) (N (C 5) (N (C 17) (C 89)))) (N (N (C 23) (N (P 5) (C 5))) (N (N (C 11) (P 11)) (N (P 23) (P 71)))))) (N (N (N (N (C 5) (N (P 59) (C 7))) (N (C 13) (N (C 61) (C 5)))) (N (N (P 3) (N (C 11) (C 17))) (N (C 7) (N (C 5) (P 11))))) (N (N (N (P 3) (N (P 23) (P 47))) (N (C 5) (N (C 7) (P 3)))) (N (N (C 11) (N (P 5) (C 5))) (N (N (C 53) (C 19)) (N (C 7) (P 11))))))) (N (N (N (N (N (C 5) (N (C 47) (P 5))) (N (P 3) (N (C 11) (C 5)))) (N (N (P 29) (N (P 11) (P 5))) (N (P 17) (N (C 5) (P 5))))) (N (N (N (C 7) (N (P 29) (C 23))) (N (C 5) (N (C 19) (C 13)))) (N (N (P 53) (N (C 7) (C 5))) (N (N (P 29) (C 37)) (N (P 3) (C 31)))))) (N (N (N (N (C 5) (N (C 7) (P 11))) (N (C 107) (N (P 5) (C 5)))) (N (N (P 23) (N (P 5) (C 7))) (N (C 17) (N (C 5) (C 43))))) (N (N (N (C 11) (N (C 109) (P 5))) (N (C 5) (N (P 23) (P 41)))) (N (N (C 13) (N (P 11) (C 5))) (N (N (C 71) (C 7)) (N (C 11) (C 53)))))))) (N (N (N (N (N (N (C 5) (N (C 17) (P 5))) (N (C 83) (N (C 7) (C 5)))) (N (N (C 13) (N (C 41) (P 3))) (N (C 11) (N (C 5) (C 7))))) (N (N (N (P 17) (N (P 5) (C 79))) (N (C 5) (N (P 5) (P 3)))) (N (N (C 7) (N (C 13) (C 5))) (N (N (P 3) (P 3)) (N (C 19) (P 5)))))) (N (N (N (N (C 5) (N (P 3) (C 29))) (N (P 5) (N (C 43) (C 5)))) (N (N (C 11) (N (C 7) (C 23))) (N (C 67) (N (C 5) (C 31))))) (N (N (N (P 5) (N (P 17) (C 7))) (N (C 5) (N (C 101) (C 11)))) (N (N (P 17) (N (P 29) (C 5))) (N (N (C 7) (P 17)) (N (C 41) (P 5))))))) (N (N (N (N (N (C 5) (N (C 61) (C 17))) (N (C 7) (N (P 101) (C 5)))) (N (N (C 23) (N (C 103) (C 13))) (N (P 5) (N (C 5) (C 19))))) (N (N (N (P 41) (N (P 3) (C 11))) (N (C 5) (N (P 29) (C 7)))) (N (N (P 17) (N (C 17) (C 5))) (N (N (C 13) (C 43)) (N (P 5) (C 7)))))) (N (N (N (N (C 5) (N (P 11) (P 3))) (N (P 5) (N (C 23) (C 5)))) (N (N (C 7) (N (P 11) (C 37))) (N (C 13) (N (C 5) (C 11))))) (N (N (N (P 3) (N (C 7) (C 41))) (N (C 5) (N (P 11) (C 47)))) (N (N (C 79) (N (P 17) (C 5))) (N (N (P 3) (C 11)) (N (C 31) (C 19))))))))
private theorem ok12 : t12.check 2400 = some 2600 := by decide

private def t13 : WTree := N (N (N (N (N (N (N (C 5) (N (C 67) (C 7))) (N (C 17) (N (P 5) (C 5)))) (N (N (P 5) (N (P 17) (C 11))) (N (C 7) (N (C 5) (P 5))))) (N (N (N (C 61) (N (P 29) (C 29))) (N (C 5) (N (C 7) (C 113)))) (N (N (C 19) (N (C 11) (C 5))) (N (N (P 71) (P 5)) (N (C 7) (P 17)))))) (N (N (N (N (C 5) (N (P 5) (P 3))) (N (P 3) (N (C 31) (C 5)))) (N (N (P 41) (N (P 11) (P 5))) (N (P 11) (N (C 5) (C 13))))) (N (N (N (C 7) (N (C 71) (C 47))) (N (C 5) (N (C 11) (C 101)))) (N (N (C 29) (N (C 7) (C 5))) (N (N (P 11) (P 3)) (N (C 23) (C 13))))))) (N (N (N (N (N (C 5) (N (C 7) (C 11))) (N (P 29) (N (C 17) (C 5)))) (N (N (C 19) (N (C 37) (C 7))) (N (P 11) (N (C 5) (P 59))))) (N (N (N (C 13) (N (C 11) (C 59))) (N (C 5) (N (P 11) (P 5)))) (N (N (C 67) (N (C 83) (C 5))) (N (N (C 17) (C 7)) (N (C 61) (C 11)))))) (N (N (N (N (C 5) (N (P 3) (P 17))) (N (P 3) (N (C 7) (C 5)))) (N (N (P 23) (N (P 3) (P 3))) (N (C 89) (N (C 5) (C 7))))) (N (N (N (P 3) (N (C 13) (P 17))) (N (C 5) (N (C 31) (C 107)))) (N (N (C 7) (N (C 19) (C 5))) (N (N (C 11) (P 3)) (N (P 5) (C 97)))))))) (N (N (N (N (N (N (C 5) (N (C 13) (P 5))) (N (P 3) (N (P 17) (C 5)))) (N (N (C 109) (N (C 7) (P 3))) (N (C 71) (N (C 5) (C 53))))) (N (N (N (C 41) (N (C 19) (C 7))) (N (C 5) (N (P 23) (C 23)))) (N (N (C 11) (N (P 5) (C 5))) (N (N (C 7) (C 17)) (N (C 59) (P 5)))))) (N (N (N (N (C 5) (N (P 3) (C 13))) (N (C 7) (N (C 11) (C 5)))) (N (N (C 37) (N (C 19) (C 47))) (N (C 61) (N (C 5) (P 3))))) (N (N (N (P 11) (N (P 23) (C 17))) (N (C 5) (N (P 59) (C 7)))) (N (N (C 101) (N (C 43) (C 5))) (N (N (P 5) (P 3)) (N (P 3) (C 7))))))) (N (N (N (N (N (C 5) (N (C 11) (C 83))) (N (C 13) (N (P 5) (C 5)))) (N (N (C 7) (N (P 3) (P 23))) (N (C 29) (N (C 5) (C 73))))) (N (N (N (C 11) (N (C 7) (C 53))) (N (C 5) (N (C 13) (P 3)))) (N (N (C 37) (N (P 47) (C 5))) (N (N (P 59) (C 127)) (N (C 11) (P 11)))))) (N (N (N (N (C 5) (N (P 5) (C 7))) (N (P 3) (N (C 13) (C 5)))) (N (N (P 5) (N (C 59) (P 3))) (N (C 7) (N (C 5) (C 23))))) (N (N (N (C 43) (N (C 29) (C 19))) (N (C 5) (N (C 7) (C 13)))) (N (N (P 5) (N (C 41) (C 5))) (N (N (C 97) (P 5)) (N (C 7) (C 107))))))))
private theorem ok13 : t13.check 2600 = some 2800 := by decide

private def t14 : WTree := N (N (N (N (N (N (N (C 5) (N (P 3) (C 67))) (N (P 5) (N (P 11) (C 5)))) (N (N (C 11) (N (C 17) (C 19))) (N (C 23) (N (C 5) (P 3))))) (N (N (N (C 7) (N (P 17) (P 5))) (N (C 5) (N (P 5) (C 11)))) (N (N (C 13) (N (C 7) (C 5))) (N (N (P 5) (P 3)) (N (P 23) (C 17)))))) (N (N (N (N (C 5) (N (C 7) (C 19))) (N (C 11) (N (P 17) (C 5)))) (N (N (C 13) (N (C 23) (C 7))) (N (C 73) (N (C 5) (P 3))))) (N (N (N (P 23) (N (P 5) (C 11))) (N (C 5) (N (C 17) (C 37)))) (N (N (C 113) (N (C 13) (C 5))) (N (N (C 19) (C 7)) (N (P 3) (P 41))))))) (N (N (N (N (N (C 5) (N (C 71) (P 3))) (N (P 29) (N (C 7) (C 5)))) (N (N (C 61) (N (C 13) (C 17))) (N (P 5) (N (C 5) (C 7))))) (N (N (N (C 89) (N (P 5) (P 11))) (N (C 5) (N (C 103) (P 11)))) (N (N (C 7) (N (C 67) (C 5))) (N (N (P 5) (C 11)) (N (C 43) (C 47)))))) (N (N (N (N (C 5) (N (C 41) (C 31))) (N (C 23) (N (C 37) (C 5)))) (N (N (P 71) (N (C 7) (C 11))) (N (C 19) (N (C 5) (P 11))))) (N (N (N (P 3) (N (P 17) (C 7))) (N (C 5) (N (P 23) (C 17)))) (N (N (C 97) (N (C 11) (C 5))) (N (N (C 7) (P 11)) (N (P 5) (C 127)))))))) (N (N (N (N (N (N (C 5) (N (C 23) (P 53))) (N (C 7) (N (C 29) (C 5)))) (N (N (C 107) (N (C 73) (C 31))) (N (C 13) (N (C 5) (P 3))))) (N (N (N (P 5) (N (P 3) (P 17))) (N (C 5) (N (C 11) (C 7)))) (N (N (C 83) (N (P 11) (C 5))) (N (N (C 47) (C 13)) (N (C 53) (C 7)))))) (N (N (N (N (C 5) (N (C 17) (C 11))) (N (P 5) (N (P 5) (C 5)))) (N (N (C 7) (N (P 23) (C 29))) (N (P 17) (N (C 5) (C 67))))) (N (N (N (P 3) (N (C 7) (C 31))) (N (C 5) (N (C 19) (P 3)))) (N (N (C 17) (N (P 11) (C 5))) (N (N (P 23) (C 23)) (N (C 13) (C 11))))))) (N (N (N (N (N (C 5) (N (C 89) (C 7))) (N (C 37) (N (P 11) (C 5)))) (N (N (C 113) (N (P 3) (C 41))) (N (C 7) (N (C 5) (C 13))))) (N (N (N (C 29) (N (P 23) (P 5))) (N (C 5) (N (C 7) (P 11)))) (N (N (C 47) (N (C 103) (C 5))) (N (N (C 11) (P 3)) (N (C 7) (C 13)))))) (N (N (N (N (C 5) (N (C 53) (C 17))) (N (C 61) (N (C 19) (C 5)))) (N (N (P 11) (N (C 11) (P 3))) (N (P 17) (N (C 5) (P 3))))) (N (N (N (C 7) (N (C 79) (P 41))) (N (C 5) (N (C 29) (P 3)))) (N (N (C 11) (N (C 7) (C 5))) (N (N (P 11) (P 5)) (N (C 19) (C 41))))))))
private theorem ok14 : t14.check 2800 = some 3000 := by decide

private def t15 : WTree := N (N (N (N (N (N (N (C 5) (N (C 7) (C 43))) (N (C 67) (N (C 11) (C 5)))) (N (N (P 71) (N (P 11) (C 7))) (N (P 11) (N (C 5) (C 17))))) (N (N (N (P 3) (N (C 13) (P 17))) (N (C 5) (N (C 23) (C 19)))) (N (N (C 59) (N (P 29) (C 5))) (N (N (P 11) (C 7)) (N (P 17) (P 5)))))) (N (N (N (N (C 5) (N (C 11) (C 37))) (N (C 17) (N (C 7) (C 5)))) (N (N (P 29) (N (C 31) (C 109))) (N (C 131) (N (C 5) (C 7))))) (N (N (N (C 11) (N (P 83) (C 13))) (N (C 5) (N (P 5) (P 17)))) (N (N (C 7) (N (P 11) (C 5))) (N (N (C 101) (P 3)) (N (C 11) (C 29))))))) (N (N (N (N (N (C 5) (N (P 23) (C 13))) (N (C 73) (N (P 5) (C 5)))) (N (N (P 5) (N (C 7) (P 23))) (N (C 11) (N (C 5) (P 3))))) (N (N (N (C 17) (N (C 31) (C 7))) (N (C 5) (N (P 11) (C 79)))) (N (N (P 5) (N (C 113) (C 5))) (N (N (C 7) (C 103)) (N (P 29) (C 19)))))) (N (N (N (N (C 5) (N (P 3) (C 59))) (N (C 7) (N (C 17) (C 5)))) (N (N (C 11) (N (C 53) (P 3))) (N (C 83) (N (C 5) (P 3))))) (N (N (N (C 97) (N (C 43) (P 17))) (N (C 5) (N (C 13) (C 7)))) (N (N (C 19) (N (C 31) (C 5))) (N (N (C 17) (P 3)) (N (P 5) (C 7)))))))) (N (N (N (N (N (N (C 5) (N (C 37) (P 11))) (N (C 11) (N (C 13) (C 5)))) (N (N (C 7) (N (C 29) (C 23))) (N (C 47) (N (C 5) (P 3))))) (N (N (N (C 19) (N (C 7) (C 11))) (N (C 5) (N (P 5) (C 13)))) (N (N (P 3) (N (P 29) (C 5))) (N (N (P 53) (C 41)) (N (P 3) (P 5)))))) (N (N (N (N (C 5) (N (C 73) (C 7))) (N (P 17) (N (C 89) (C 5)))) (N (N (C 19) (N (P 3) (P 17))) (N (C 7) (N (C 5) (C 11))))) (N (N (N (C 67) (N (C 37) (P 29))) (N (C 5) (N (C 7) (C 109)))) (N (N (C 13) (N (P 47) (C 5))) (N (N (C 79) (C 11)) (N (C 7) (P 17))))))) (N (N (N (N (N (C 5) (N (P 11) (P 3))) (N (C 127) (N (C 23) (C 5)))) (N (N (C 13) (N (P 5) (C 11))) (N (P 11) (N (C 5) (C 61))))) (N (N (N (C 7) (N (C 41) (C 17))) (N (C 5) (N (P 5) (C 83)))) (N (N (P 29) (N (C 7) (C 5))) (N (N (P 23) (P 5)) (N (C 137) (C 43)))))) (N (N (N (N (C 5) (N (C 7) (C 23))) (N (P 107) (N (P 5) (C 5)))) (N (N (C 17) (N (C 13) (C 7))) (N (C 97) (N (C 5) (P 3))))) (N (N (N (C 31) (N (C 19) (P 5))) (N (C 5) (N (C 11) (P 11)))) (N (N (P 5) (N (C 29) (C 5))) (N (N (P 11) (C 7)) (N (C 17) (C 73))))))))
private theorem ok15 : t15.check 3000 = some 3200 := by decide

private def t16 : WTree := N (N (N (N (N (N (N (C 5) (N (P 29) (C 11))) (N (C 47) (N (C 7) (C 5)))) (N (N (C 71) (N (C 19) (C 13))) (N (P 17) (N (C 5) (C 7))))) (N (N (N (C 37) (N (C 11) (P 11))) (N (C 5) (N (P 41) (C 43)))) (N (N (C 7) (N (P 29) (C 5))) (N (N (C 13) (C 61)) (N (C 23) (C 11)))))) (N (N (N (N (C 5) (N (C 19) (C 107))) (N (P 17) (N (P 11) (C 5)))) (N (N (P 53) (N (C 7) (P 3))) (N (C 13) (N (C 5) (P 3))))) (N (N (N (P 3) (N (P 5) (C 7))) (N (C 5) (N (C 53) (P 11)))) (N (N (P 3) (N (P 5) (C 5))) (N (N (C 7) (C 13)) (N (C 101) (C 17))))))) (N (N (N (N (N (C 5) (N (C 109) (C 29))) (N (C 7) (N (C 59) (C 5)))) (N (N (P 3) (N (C 11) (P 3))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (P 41) (N (P 3) (C 19))) (N (C 5) (N (C 17) (C 7)))) (N (N (C 11) (N (C 23) (C 5))) (N (N (C 67) (C 73)) (N (C 13) (C 7)))))) (N (N (N (N (C 5) (N (P 5) (C 71))) (N (C 103) (N (C 11) (C 5)))) (N (N (C 7) (N (P 11) (C 17))) (N (P 47) (N (C 5) (C 13))))) (N (N (N (P 3) (N (C 7) (P 17))) (N (C 5) (N (P 3) (C 23)))) (N (N (P 5) (N (C 53) (C 5))) (N (N (C 131) (C 47)) (N (P 5) (C 13)))))))) (N (N (N (N (N (N (C 5) (N (C 11) (C 7))) (N (C 43) (N (C 79) (C 5)))) (N (N (P 3) (N (C 89) (P 3))) (N (C 7) (N (C 5) (C 31))))) (N (N (N (C 11) (N (C 59) (P 17))) (N (C 5) (N (C 7) (C 17)))) (N (N (P 5) (N (P 11) (C 5))) (N (N (C 19) (P 5)) (N (C 7) (P 11)))))) (N (N (N (N (C 5) (N (P 53) (C 41))) (N (P 17) (N (P 5) (C 5)))) (N (N (P 3) (N (P 5) (C 83))) (N (C 11) (N (C 5) (P 3))))) (N (N (N (C 7) (N (C 13) (C 29))) (N (C 5) (N (P 3) (C 31)))) (N (N (P 3) (N (C 7) (C 5))) (N (N (C 43) (C 53)) (N (C 71) (C 101))))))) (N (N (N (N (N (C 5) (N (C 7) (P 3))) (N (P 5) (N (P 5) (C 5)))) (N (N (C 11) (N (P 5) (C 7))) (N (C 19) (N (C 5) (C 23))))) (N (N (N (P 3) (N (P 5) (C 13))) (N (C 5) (N (P 41) (C 11)))) (N (N (C 17) (N (P 5) (C 5))) (N (N (P 3) (C 7)) (N (C 31) (P 5)))))) (N (N (N (N (C 5) (N (P 3) (C 13))) (N (C 11) (N (C 7) (C 5)))) (N (N (C 103) (N (P 3) (C 79))) (N (C 23) (N (C 5) (C 7))))) (N (N (N (P 17) (N (P 29) (C 11))) (N (C 5) (N (C 47) (P 5)))) (N (N (C 7) (N (P 29) (C 5))) (N (N (C 89) (C 19)) (N (P 23) (P 11))))))))
private theorem ok16 : t16.check 3200 = some 3400 := by decide

private def t17 : WTree := N (N (N (N (N (N (N (C 5) (N (P 3) (C 17))) (N (C 13) (N (C 31) (C 5)))) (N (N (P 3) (N (C 7) (C 113))) (N (C 41) (N (C 5) (C 11))))) (N (N (N (P 5) (N (P 5) (C 7))) (N (C 5) (N (C 13) (P 3)))) (N (N (C 73) (N (C 17) (C 5))) (N (N (C 7) (C 11)) (N (P 5) (P 17)))))) (N (N (N (N (C 5) (N (C 29) (C 131))) (N (C 7) (N (C 13) (C 5)))) (N (N (C 59) (N (C 43) (C 11))) (N (C 37) (N (C 5) (C 17))))) (N (N (N (P 11) (N (C 47) (P 47))) (N (C 5) (N (C 107) (C 7)))) (N (N (P 83) (N (C 11) (C 5))) (N (N (P 5) (C 137)) (N (P 5) (C 7))))))) (N (N (N (N (N (C 5) (N (C 139) (P 23))) (N (C 17) (N (C 19) (C 5)))) (N (N (C 7) (N (P 3) (P 53))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (C 79) (N (C 7) (P 29))) (N (C 5) (N (C 11) (P 3)))) (N (N (C 13) (N (C 109) (C 5))) (N (N (C 37) (C 67)) (N (C 19) (P 11)))))) (N (N (N (N (C 5) (N (C 23) (C 7))) (N (P 17) (N (P 29) (C 5)))) (N (N (C 13) (N (P 17) (P 5))) (N (C 7) (N (C 5) (P 29))))) (N (N (N (C 17) (N (C 11) (P 29))) (N (C 5) (N (C 7) (C 19)))) (N (N (P 23) (N (C 13) (C 5))) (N (N (P 3) (C 31)) (N (C 7) (C 11)))))))) (N (N (N (N (N (N (C 5) (N (P 3) (P 11))) (N (P 3) (N (C 17) (C 5)))) (N (N (C 53) (N (C 13) (C 37))) (N (P 17) (N (C 5) (C 19))))) (N (N (N (C 7) (N (C 29) (P 47))) (N (C 5) (N (P 5) (P 5)))) (N (N (C 43) (N (C 7) (C 5))) (N (N (C 11) (C 23)) (N (P 3) (P 5)))))) (N (N (N (N (C 5) (N (C 7) (C 61))) (N (C 31) (N (P 59) (C 5)))) (N (N (P 3) (N (C 11) (C 7))) (N (C 127) (N (C 5) (P 5))))) (N (N (N (P 3) (N (C 17) (C 67))) (N (C 5) (N (C 79) (C 29)))) (N (N (C 11) (N (P 5) (C 5))) (N (N (C 13) (C 7)) (N (C 107) (C 19))))))) (N (N (N (N (N (C 5) (N (C 101) (P 23))) (N (P 3) (N (C 7) (C 5)))) (N (N (P 5) (N (P 5) (C 131))) (N (C 13) (N (C 5) (C 7))))) (N (N (N (P 3) (N (P 23) (C 73))) (N (C 5) (N (P 5) (P 17)))) (N (N (C 7) (N (P 17) (C 5))) (N (N (C 29) (C 13)) (N (C 41) (C 89)))))) (N (N (N (N (C 5) (N (C 11) (P 5))) (N (C 109) (N (C 47) (C 5)))) (N (N (P 3) (N (C 7) (P 3))) (N (C 137) (N (C 5) (P 5))))) (N (N (N (C 11) (N (C 61) (C 7))) (N (C 5) (N (C 23) (P 11)))) (N (N (P 23) (N (P 5) (C 5))) (N (N (C 7) (P 23)) (N (C 11) (P 47))))))))
private theorem ok17 : t17.check 3400 = some 3600 := by decide

private def t18 : WTree := N (N (N (N (N (N (N (C 5) (N (P 71) (P 11))) (N (C 7) (N (C 43) (C 5)))) (N (N (C 17) (N (P 3) (C 59))) (N (C 11) (N (C 5) (C 13))))) (N (N (N (C 53) (N (P 47) (C 23))) (N (C 5) (N (P 3) (C 7)))) (N (N (P 23) (N (C 37) (C 5))) (N (N (C 31) (P 17)) (N (C 17) (C 7)))))) (N (N (N (N (C 5) (N (C 47) (P 17))) (N (P 3) (N (C 29) (C 5)))) (N (N (C 7) (N (C 71) (P 29))) (N (C 113) (N (C 5) (P 29))))) (N (N (N (C 13) (N (C 7) (P 17))) (N (C 5) (N (P 11) (C 11)))) (N (N (P 5) (N (C 19) (C 5))) (N (N (P 3) (C 43)) (N (P 3) (C 61))))))) (N (N (N (N (N (C 5) (N (P 29) (C 7))) (N (C 11) (N (P 5) (C 5)))) (N (N (C 37) (N (C 17) (C 29))) (N (C 7) (N (C 5) (C 127))))) (N (N (N (P 3) (N (C 13) (C 11))) (N (C 5) (N (C 7) (C 59)))) (N (N (P 5) (N (C 97) (C 5))) (N (N (P 3) (P 3)) (N (C 7) (C 17)))))) (N (N (N (N (C 5) (N (C 13) (P 3))) (N (P 17) (N (P 29) (C 5)))) (N (N (P 3) (N (C 19) (C 23))) (N (P 11) (N (C 5) (C 11))))) (N (N (N (C 7) (N (P 3) (C 13))) (N (C 5) (N (C 17) (P 41)))) (N (N (C 37) (N (C 7) (C 5))) (N (N (C 41) (C 11)) (N (P 3) (C 79)))))))) (N (N (N (N (N (N (C 5) (N (C 7) (C 13))) (N (C 71) (N (P 5) (C 5)))) (N (N (C 23) (N (P 3) (C 7))) (N (P 11) (N (C 5) (P 5))))) (N (N (N (P 5) (N (P 3) (C 31))) (N (C 5) (N (C 29) (P 71)))) (N (N (C 53) (N (C 11) (C 5))) (N (N (C 137) (C 7)) (N (P 3) (P 11)))))) (N (N (N (N (C 5) (N (C 59) (P 5))) (N (C 13) (N (C 7) (C 5)))) (N (N (P 5) (N (P 5) (C 43))) (N (P 29) (N (C 5) (C 7))))) (N (N (N (C 41) (N (P 23) (C 19))) (N (C 5) (N (C 11) (C 17)))) (N (N (C 7) (N (P 11) (C 5))) (N (N (P 3) (C 113)) (N (C 83) (C 149))))))) (N (N (N (N (N (C 5) (N (P 59) (C 11))) (N (C 101) (N (C 13) (C 5)))) (N (N (P 5) (N (C 7) (C 19))) (N (C 17) (N (C 5) (P 3))))) (N (N (N (C 107) (N (C 11) (C 7))) (N (C 5) (N (C 97) (C 13)))) (N (N (P 29) (N (P 5) (C 5))) (N (N (C 7) (P 11)) (N (P 5) (C 11)))))) (N (N (N (N (C 5) (N (C 17) (C 19))) (N (C 7) (N (P 17) (C 5)))) (N (N (P 5) (N (P 5) (C 73))) (N (P 5) (N (C 5) (P 3))))) (N (N (N (P 41) (N (C 127) (P 89))) (N (C 5) (N (P 5) (C 7)))) (N (N (C 13) (N (P 5) (C 5))) (N (N (C 11) (P 5)) (N (C 23) (C 7))))))))
private theorem ok18 : t18.check 3600 = some 3800 := by decide

private def t19 : WTree := N (N (N (N (N (N (N (C 5) (N (P 23) (P 3))) (N (C 29) (N (C 37) (C 5)))) (N (N (C 7) (N (C 11) (P 29))) (N (P 11) (N (C 5) (P 5))))) (N (N (N (P 3) (N (C 7) (C 47))) (N (C 5) (N (P 23) (P 47)))) (N (N (C 11) (N (C 13) (C 5))) (N (N (C 23) (P 5)) (N (P 17) (C 53)))))) (N (N (N (N (C 5) (N (P 29) (C 7))) (N (P 3) (N (C 11) (C 5)))) (N (N (C 83) (N (C 13) (P 17))) (N (C 7) (N (C 5) (P 53))))) (N (N (N (P 3) (N (C 31) (P 5))) (N (C 5) (N (C 7) (P 11)))) (N (N (P 23) (N (C 17) (C 5))) (N (N (P 29) (P 3)) (N (C 7) (P 11))))))) (N (N (N (N (N (C 5) (N (C 11) (P 5))) (N (C 19) (N (C 101) (C 5)))) (N (N (C 73) (N (C 79) (C 13))) (N (P 11) (N (C 5) (C 17))))) (N (N (N (C 7) (N (C 97) (P 29))) (N (C 5) (N (P 3) (C 23)))) (N (N (C 139) (N (C 7) (C 5))) (N (N (C 13) (C 19)) (N (C 11) (C 67)))))) (N (N (N (N (C 5) (N (C 7) (C 53))) (N (C 17) (N (P 47) (C 5)))) (N (N (P 23) (N (P 3) (C 7))) (N (C 11) (N (C 5) (P 3))))) (N (N (N (P 5) (N (P 3) (P 29))) (N (C 5) (N (C 19) (P 11)))) (N (N (C 61) (N (P 11) (C 5))) (N (N (C 103) (C 7)) (N (C 149) (P 29)))))))) (N (N (N (N (N (N (C 5) (N (C 41) (P 3))) (N (C 59) (N (C 7) (C 5)))) (N (N (C 11) (N (P 5) (C 47))) (N (P 17) (N (C 5) (C 7))))) (N (N (N (C 17) (N (C 23) (C 83))) (N (C 5) (N (C 71) (C 11)))) (N (N (C 7) (N (C 29) (C 5))) (N (N (P 3) (P 17)) (N (C 13) (P 5)))))) (N (N (N (N (C 5) (N (P 3) (P 5))) (N (C 11) (N (C 17) (C 5)))) (N (N (C 31) (N (C 7) (P 17))) (N (P 11) (N (C 5) (C 13))))) (N (N (N (P 3) (N (P 29) (C 7))) (N (C 5) (N (C 67) (C 41)))) (N (N (P 17) (N (P 29) (C 5))) (N (N (C 7) (P 11)) (N (C 19) (C 13))))))) (N (N (N (N (N (C 5) (N (C 131) (C 37))) (N (C 7) (N (C 61) (C 5)))) (N (N (P 23) (N (P 3) (P 5))) (N (C 23) (N (C 5) (C 11))))) (N (N (N (C 13) (N (C 17) (P 71))) (N (C 5) (N (P 3) (C 7)))) (N (N (P 3) (N (P 29) (C 5))) (N (N (P 3) (C 11)) (N (C 113) (C 7)))))) (N (N (N (N (C 5) (N (C 107) (C 29))) (N (P 3) (N (P 17) (C 5)))) (N (N (C 7) (N (C 23) (C 11))) (N (P 11) (N (C 5) (C 19))))) (N (N (N (C 71) (N (C 7) (C 37))) (N (C 5) (N (C 43) (P 3)))) (N (N (C 31) (N (C 11) (C 5))) (N (N (P 11) (C 17)) (N (P 5) (C 103))))))))
private theorem ok19 : t19.check 3800 = some 4000 := by decide

private theorem all_ok (x : ℕ) (hx : x < 4000) (hqp : (6 * x + 5).Prime) :
    ∃ d : ℕ, 0 < d ∧ d < 6 * x + 5 ∧ (6 * x + 5 - d).Prime ∧ (6 * x + 5 + d).Prime := by
  by_cases h0 : x < 200
  · exact t0.exists_of_check 0 200 x ok0 (by omega) h0 (by omega) hqp
  by_cases h1 : x < 400
  · exact t1.exists_of_check 200 400 x ok1 (by omega) h1 (by omega) hqp
  by_cases h2 : x < 600
  · exact t2.exists_of_check 400 600 x ok2 (by omega) h2 (by omega) hqp
  by_cases h3 : x < 800
  · exact t3.exists_of_check 600 800 x ok3 (by omega) h3 (by omega) hqp
  by_cases h4 : x < 1000
  · exact t4.exists_of_check 800 1000 x ok4 (by omega) h4 (by omega) hqp
  by_cases h5 : x < 1200
  · exact t5.exists_of_check 1000 1200 x ok5 (by omega) h5 (by omega) hqp
  by_cases h6 : x < 1400
  · exact t6.exists_of_check 1200 1400 x ok6 (by omega) h6 (by omega) hqp
  by_cases h7 : x < 1600
  · exact t7.exists_of_check 1400 1600 x ok7 (by omega) h7 (by omega) hqp
  by_cases h8 : x < 1800
  · exact t8.exists_of_check 1600 1800 x ok8 (by omega) h8 (by omega) hqp
  by_cases h9 : x < 2000
  · exact t9.exists_of_check 1800 2000 x ok9 (by omega) h9 (by omega) hqp
  by_cases h10 : x < 2200
  · exact t10.exists_of_check 2000 2200 x ok10 (by omega) h10 (by omega) hqp
  by_cases h11 : x < 2400
  · exact t11.exists_of_check 2200 2400 x ok11 (by omega) h11 (by omega) hqp
  by_cases h12 : x < 2600
  · exact t12.exists_of_check 2400 2600 x ok12 (by omega) h12 (by omega) hqp
  by_cases h13 : x < 2800
  · exact t13.exists_of_check 2600 2800 x ok13 (by omega) h13 (by omega) hqp
  by_cases h14 : x < 3000
  · exact t14.exists_of_check 2800 3000 x ok14 (by omega) h14 (by omega) hqp
  by_cases h15 : x < 3200
  · exact t15.exists_of_check 3000 3200 x ok15 (by omega) h15 (by omega) hqp
  by_cases h16 : x < 3400
  · exact t16.exists_of_check 3200 3400 x ok16 (by omega) h16 (by omega) hqp
  by_cases h17 : x < 3600
  · exact t17.exists_of_check 3400 3600 x ok17 (by omega) h17 (by omega) hqp
  by_cases h18 : x < 3800
  · exact t18.exists_of_check 3600 3800 x ok18 (by omega) h18 (by omega) hqp
  exact t19.exists_of_check 3800 4000 x ok19 (by omega) hx (by omega) hqp

end OMA.Proof_oeis_a127329_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a127329_R1_H2_R1.H1 := by
  intro q hq h5 hle hmod
  have hx : q / 6 < 4000 := by omega
  have hxq : 6 * (q / 6) + 5 = q := by omega
  rw [← hxq] at hq ⊢
  exact OMA.Proof_oeis_a127329_R1_H2_R1_H1.all_ok (q / 6) hx hq
