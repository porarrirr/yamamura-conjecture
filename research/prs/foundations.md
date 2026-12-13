# ガロア群と判別式への帰着

[現行の研究課題](../README.md) · [区分と復元手順](../archive/README.md)

2026-12-13 の保存分 29 件。CI は保存時のブランチ先端での記録。

## 多項式と判別式の基本性質

| PR | 題名 | 整理区分 | ソース | CI |
| --- | --- | --- | --- | --- |
| [#151](https://github.com/porarrirr/yamamura-conjecture/pull/151) | Formalize discriminant nonsquareness: Prop. 1, odd prime powers, and Bands m=1,2 | 再利用候補 | [`bc18e6c8`](https://github.com/porarrirr/yamamura-conjecture/tree/bc18e6c82e6a75d868fd3bbc93e84821f21f3e4d) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48231091334) |
| [#148](https://github.com/porarrirr/yamamura-conjecture/pull/148) | Formalize separability of the truncated logarithm | 再利用候補 | [`35a33aaa`](https://github.com/porarrirr/yamamura-conjecture/tree/35a33aaa4a5deb0fa39e983b07d0c0c96c0f090a) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48230829302) |
| [#124](https://github.com/porarrirr/yamamura-conjecture/pull/124) | Formalize discriminant positivity and nonsquare obstructions | 再利用候補 | [`a7ee29cf`](https://github.com/porarrirr/yamamura-conjecture/tree/a7ee29cfa3b6bdcb0758b0ff7700d795343253bc) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48228119461) |
| [#117](https://github.com/porarrirr/yamamura-conjecture/pull/117) | Kernel-check the nonsquare-discriminant reduction to Yamamura’s fixed target | Lean収録 | [`e5a17319`](https://github.com/porarrirr/yamamura-conjecture/tree/e5a1731966538a1850e8a373952104946b1224af) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48227482219) |
| [#106](https://github.com/porarrirr/yamamura-conjecture/pull/106) | Formalize complex conjugation and prime-band reductions | 再利用候補 | [`e181c43e`](https://github.com/porarrirr/yamamura-conjecture/tree/e181c43eeee89d9cefc434091d44575d518e43f6) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48225361439) |
| [#88](https://github.com/porarrirr/yamamura-conjecture/pull/88) | Formalize core algebraic properties, separability, prime irreducibility, real roots, and n≡2,3(mod 4) Galois action | 再利用候補 | [`72b8d19c`](https://github.com/porarrirr/yamamura-conjecture/tree/72b8d19cdad503dea7096fce319f16110a0d2899) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48223765299) |
| [#54](https://github.com/porarrirr/yamamura-conjecture/pull/54) | Formalize the truncated logarithm derivative and resultant | 再利用候補 | [`c80267b2`](https://github.com/porarrirr/yamamura-conjecture/tree/c80267b2440039ecdadbfd1b4c60d11f31800496) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48220944920) |
| [#24](https://github.com/porarrirr/yamamura-conjecture/pull/24) | Prove exact half-degree compression of odd discriminant resultants in Lean | 再利用候補 | [`7a42b85c`](https://github.com/porarrirr/yamamura-conjecture/tree/7a42b85ce63861b549e253b775df5837eb25e0df) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48222194295) |
| [#3](https://github.com/porarrirr/yamamura-conjecture/pull/3) | Halve odd-degree discriminant resultants using cyclotomic traces | 探索資料 | [`3208e371`](https://github.com/porarrirr/yamamura-conjecture/tree/3208e37107d15fb189b1862924c1d9c3523b38c8) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48306366545) |

## 交代群の包含と小さい次数

| PR | 題名 | 整理区分 | ソース | CI |
| --- | --- | --- | --- | --- |
| [#286](https://github.com/porarrirr/yamamura-conjecture/pull/286) | Construct a rational Galois transposition for degree 25 without a discriminant | 探索資料 | [`0dab6f36`](https://github.com/porarrirr/yamamura-conjecture/tree/0dab6f36cff919fb09a7254e78568e69714a3a6f) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48251960232) |
| [#282](https://github.com/porarrirr/yamamura-conjecture/pull/282) | Verify the degree-25 residue factorization and Frobenius orbits modulo 751 | 同一ソース | [`2b913e08`](https://github.com/porarrirr/yamamura-conjecture/tree/2b913e08ed1a4d71e8bbb7ff5e9baad5e73b8574) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48249600964) |
| [#147](https://github.com/porarrirr/yamamura-conjecture/pull/147) | Close degrees 4–11 by exact unramified Frobenius cycle certificates | 探索資料 | [`839a34f2`](https://github.com/porarrirr/yamamura-conjecture/tree/839a34f29dde67dbd65767d83257a40defe73a8f) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48347989560) |
| [#143](https://github.com/porarrirr/yamamura-conjecture/pull/143) | Prove the p-adic two-factor pattern and connect alternating containment for n ≥ 12 | Lean収録 | [`4e75dae8`](https://github.com/porarrirr/yamamura-conjecture/tree/4e75dae8d30a3fc0026882dd989221b5ca18fc45) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48230226046) |
| [#132](https://github.com/porarrirr/yamamura-conjecture/pull/132) | Kernel-check Jordan and the local-degree route to alternating containment | Lean収録 | [`f052c663`](https://github.com/porarrirr/yamamura-conjecture/tree/f052c6636c8086126981e89080c6bbb47b9a94ee) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48230202135) |

## 慣性群と根の置換

| PR | 題名 | 整理区分 | ソース | CI |
| --- | --- | --- | --- | --- |
| [#435](https://github.com/porarrirr/yamamura-conjecture/pull/435) | Formalize active-orbit valuations and six infinite symmetric-Galois families | 探索資料 | [`fdd3e037`](https://github.com/porarrirr/yamamura-conjecture/tree/fdd3e037843e6c4b4789759a461ca44ee326355a) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48334348076) |
| [#299](https://github.com/porarrirr/yamamura-conjecture/pull/299) | Determine full Frobenius characters of outer Newton shells and restrict V4 prime selection | 探索資料 | [`c8c2e2a5`](https://github.com/porarrirr/yamamura-conjecture/tree/c8c2e2a5c2a0197197a21c786d93b6bfb45b5a4e) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48379745818) |
| [#288](https://github.com/porarrirr/yamamura-conjecture/pull/288) | Decouple deep/complementary Galois signs via V4 actions and derive multi-shell singular cluster parity | 障害記録あり | [`3bf740e5`](https://github.com/porarrirr/yamamura-conjecture/tree/3bf740e58d2eb654765ad29ed794fc28e2eab5e0) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48376124546) |
| [#285](https://github.com/porarrirr/yamamura-conjecture/pull/285) | Formalize the p-adic integral root and residue-action bridge above the degree | 同一ソース | [`f2de7ecb`](https://github.com/porarrirr/yamamura-conjecture/tree/f2de7ecb85c127f63eeb688588b6bec227c68800) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48251239148) |
| [#280](https://github.com/porarrirr/yamamura-conjecture/pull/280) | Formalize local-to-global odd root permutations and quadratic isolation | 探索資料 | [`7ac81d24`](https://github.com/porarrirr/yamamura-conjecture/tree/7ac81d24e2efbad16d6dff133717ca869aa9702a) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48251242416) |
| [#271](https://github.com/porarrirr/yamamura-conjecture/pull/271) | Split deep critical pairs equivariantly by linear square deformation at all odd primes | 探索資料 | [`392cfe79`](https://github.com/porarrirr/yamamura-conjecture/tree/392cfe793dceecd57f74d97fed70ba295b7597ea) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48372459154) |
| [#261](https://github.com/porarrirr/yamamura-conjecture/pull/261) | Extend deep critical disk deformation to ramified square-degree primes | 探索資料 | [`8a144240`](https://github.com/porarrirr/yamamura-conjecture/tree/8a14424096f5d7d91fb06997d1cdc66d17a906a0) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48370060441) |
| [#257](https://github.com/porarrirr/yamamura-conjecture/pull/257) | Isolate deep critical disks and stabilize complementary Galois actions in arbitrary prime-power bands | 探索資料 | [`04fe3c04`](https://github.com/porarrirr/yamamura-conjecture/tree/04fe3c04860e294ad07a41e51f7ea5957f07a9a4) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48369428219) |
| [#243](https://github.com/porarrirr/yamamura-conjecture/pull/243) | Derive direct tame-inertia permutation parity in arbitrary first-exponent bands | 障害記録あり | [`3619ad70`](https://github.com/porarrirr/yamamura-conjecture/tree/3619ad702a8daef3181f0763e29e01d07d4ff985) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48366793739) |
| [#242](https://github.com/porarrirr/yamamura-conjecture/pull/242) | Determine affine local root actions and exact singular second-band inertia parity | 同一ソース | [`be4fb551`](https://github.com/porarrirr/yamamura-conjecture/tree/be4fb5517ef775b9d84e364473a4e069e710f789) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48366652325) |
| [#237](https://github.com/porarrirr/yamamura-conjecture/pull/237) | Construct odd inertia directly from wild root clusters and good-prime double roots | 同一ソース | [`62d3d255`](https://github.com/porarrirr/yamamura-conjecture/tree/62d3d255c4ae1c62460634bf962c7bddd92971e7) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48364975760) |
| [#236](https://github.com/porarrirr/yamamura-conjecture/pull/236) | Construct odd local permutations via tame pairs and affine root clusters | 同一ソース | [`7d5f4838`](https://github.com/porarrirr/yamamura-conjecture/tree/7d5f4838ca50b1466c112fa7b0f594921f1b00b6) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48364832351) |
| [#232](https://github.com/porarrirr/yamamura-conjecture/pull/232) | Construct odd Galois permutations directly from tame inertia and affine root clusters | 同一ソース | [`0fa3c212`](https://github.com/porarrirr/yamamura-conjecture/tree/0fa3c21212cb0f8699754cad9b6081c0a23883c8) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48363899183) |

## 奇平方次数への接続

| PR | 題名 | 整理区分 | ソース | CI |
| --- | --- | --- | --- | --- |
| [#796](https://github.com/porarrirr/yamamura-conjecture/pull/796) | Prove the odd-square Galois equivalence and certify all odd roots below 1,284,239 in Lean | Lean収録 | [`4fafec40`](https://github.com/porarrirr/yamamura-conjecture/tree/4fafec407a57c49a87e9e27fb822d365e5db8242) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48981181394) |
| [#795](https://github.com/porarrirr/yamamura-conjecture/pull/795) | Integrate the exact odd-square Galois implication and audit its open arithmetic premise | 探索資料 | [`d364cd15`](https://github.com/porarrirr/yamamura-conjecture/tree/d364cd15d4b6d3e18f5991be2248421809b8d88d) | [成功](https://github.com/porarrirr/yamamura-conjecture/actions/runs/48980945453) |
