# `BB(9) > G₆₄`：9 状态 2 符号空白纸带图灵机 `P6_G64` 完整数学证明与 Lean 4 形式化认证

> **English Summary**: This release package contains a complete, self-contained mathematical proof and a **zero-Mathlib, zero-`sorry`, zero-custom-axiom Lean 4.16.0** formal verification that the 9-state, 2-symbol blank-tape Turing machine **`P6_G64`** (`1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---`) halts unconditionally from the all-zero blank tape at the unique halting slot `I1` and strictly exceeds Graham's number $G_{64}$ (in fact, $S(9) \ge \Sigma(9) \ge \Sigma(\text{P6\_G64}) > G_{3\uparrow\uparrow\uparrow 3} \ggg G_{64}$) in **both** ones left on the tape ($\Sigma$) and halting steps ($S$). All top-level theorems in `lean4/BB9/Main.lean` are stated directly over textbook `Int → Bool` blank-tape semantics and verified by the Lean 4 kernel using only standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 1. 核心结果一览

- **图灵机规范串（Standard TNF，9 状态 `A..I`，2 符号 `{0, 1}`，从状态 `A` 与全 `0` 空白纸带启动）**：
  ```text
  1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---
  ```
  - 共 17 条已定义转移，唯一停机槽为 `I1 = ---`。
  - 完整 9×2 转移表：

| 状态 | 读 `0`（写 / 移 / 次态） | 读 `1`（写 / 移 / 次态） |
| :---: | :---: | :---: |
| **`A`** *(起点)* | `1 R C` | `1 R A` |
| **`B`** | `1 R A` | `0 R G` |
| **`C`** | `0 R D` | `0 L H` |
| **`D`** | `0 L E` | `0 L D` |
| **`E`** | `0 L F` | `1 L E` |
| **`F`** | `1 R B` | `1 L F` |
| **`G`** | `0 L D` | `0 R A` |
| **`H`** | `1 L G` | `0 L I` |
| **`I`** | `1 L H` | **`HALT` (`---`)** |

- **已证主定理**（对标准忙碌海狸步数函数 $S(n) = \mathrm{BB}(n)$、停机 `1` 数函数 $\Sigma(n)$ 与标准 Graham 数 $G_0 = 4,\; G_{n+1} = 3\uparrow^{G_n} 3$）：
  $$S(9) \ge \Sigma(9) \ge \Sigma(\text{P6\_G64}) > G_{3\uparrow\uparrow\uparrow 3} > G_{64}$$

- **核心证明机理**：
  - 前 7 个状态 `A..G` 负责操作纸带上的整数序列并实现高速增长（与经典 7 状态图灵机 `champ_231` 仅差 `A, B` 状态互换），新增的 2 个状态 `H, I` 在序列清空后经 `C1 = 0LH` 参与运行，决定停机或进入下一轮。
  - 从全 `0` 空白纸带出发经精确 **535 步** 到达初始序列 $K(0, 1, 1, 1;\; 4, 0)$，第 1 轮清零产生精确关系 $2 B_1 + 9 = 5 \cdot 3^{M_1 + 1}$，其中 $M_1 > 3\uparrow\uparrow\uparrow 3 > 64$。
  - 每轮序列清空后，状态 `H, I` 按序列长度 $k_r \bmod 3$ 分出三种情形：$k_r \equiv 0$ 直接停机于 `I1`；$k_r \equiv 1$ 进入长度满足 $3 k_{r+1} + 2 k_r = 3 B_r + 5$ 的新序列；$k_r \equiv 2$ 进入长度满足 $3 k_{r+1} + 2 k_r = 3 B_r + 1$ 的新序列。
  - 令 $q_r := 2 k_r + 5 \in \mathbb{Z}$，从第 4 轮起每轮将 $q_r$ 中因子 $3$ 的幂次严格减 $1$：
    $$3^{M_1 + 1 - j} \mid \big(q_{4+j} - (-2)^j \cdot 20 \cdot 3^{M_1 - 1 - j}\big) \qquad (0 \le j \le M_1 - 1).$$
  - 由于 $-2 \equiv 1 \pmod 3$，无论 $M_1$ 为奇为偶，第 $M_1 + 3$ 轮必然满足 $q_{M_1+3} \equiv 20 \equiv 2 \pmod 3 \iff k_{M_1+3} \equiv 0 \pmod 3$，从而停机于 `I1`，此时纸带右侧完整保留超过 $G_{3\uparrow\uparrow\uparrow 3}$ 个 `1`。

---

## 2. 目录结构

```text
BB9_G64_P6_FormalProof/
├── README.md                                  # 本说明文档
├── docs/
│   ├── PROOF_CONCISE.md                       # ★ 推荐阅读：面向人类读者的精炼版完整数学证明（约 200 行）
│   ├── BB9_G64_REVIEW_MANUSCRIPT.md           # 完整自包含技术审稿稿（含 18 条局部转移逐比特明细与 10 项核查表，适合 AI 逐格审稿）
│   ├── P6_G64_PROOF_OUTLINE.md                # 原始证明大纲
│   └── P6_G64_REDTEAM_AUDIT.md                # 独立第三方复核审计报告
├── lean4/                                     # 纯 Lean 4.16.0 零 Mathlib 形式化工程（共 3,113 行）
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── lean-toolchain                         # leanprover/lean4:v4.16.0
│   ├── BB9.lean                               # 顶层汇入与 #print axioms 公理核验入口
│   └── BB9/
│       ├── TM.lean                            # (576 行) 核心语义定义：标准 Int→Bool 纸带、Σ≤S、等价性与局部转移验证
│       ├── Bound.lean                         # (349 行) U/W 清零函数、精确幂次律、Knuth 上箭头与 Graham 数下界
│       ├── Arith3Adic.lean                    # (225 行) 纯整数因子 3 幂次递减停机算术
│       ├── CoreRules.lean                     # (758 行) 7 态子机基本变换与通用清零引理
│       ├── GadgetRules.lean                   # (794 行) H/I 模 3 分支转移与单轮转移引理
│       └── Main.lean                          # (401 行) 535 步启动、M1+3 轮停机归纳与顶层主定理
└── verify/                                    # 零依赖独立验证脚本（Node.js / Rust）
    ├── symbolic_proof_p6.mjs                  # 18 条局部转移自动核验（含左右边界越界检查）
    ├── prove_p6_arithmetic.mjs                # 任意精度 BigInt 算术轨道核验
    ├── redteam_complete_symbolic_proof.rs     # 独立符号证明检查器（Rust 单文件）
    ├── redteam_p6_g64.rs                      # 空白带前 535 步逐格模拟核验（Rust 单文件）
    ├── redteam_p6_full_audit.rs               # 多种边界组合逐格压力核验（Rust 单文件）
    └── verify_all.sh                          # 一键复现验证脚本（Linux / macOS / Git Bash）
```

---

## 3. 快速复现与独立检验

### 3.1 Lean 4 内核从零编译与公理审计（最高可信度）

无需安装 Mathlib 或任何第三方依赖，仅需官方 [Lean 4](https://lean-lang.org/)（`leanprover/lean4:v4.16.0`，`elan` 会按 `lean-toolchain` 自动匹配）：

```bash
cd lean4
lake clean && lake build
```

预期完整输出（0 错误、0 警告、0 `sorry`、0 自定义 `axiom`、0 `native_decide`）：

```text
✔ [2/9] Built BB9.TM
✔ [3/9] Built BB9.Bound
✔ [4/9] Built BB9.Arith3Adic
✔ [5/9] Built BB9.CoreRules
✔ [6/9] Built BB9.GadgetRules
✔ [7/9] Built BB9.Main
ℹ [8/9] Built BB9
info: BB9.lean:8:0: 'BB9.P6_G64_standard_string' does not depend on any axioms
info: BB9.lean:9:0: 'BB9.P6_G64_beats_G64' depends on axioms: [propext, Classical.choice, Quot.sound]
info: BB9.lean:10:0: 'BB9.P6_G64_halts_exceeding_G_pent3' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
```

关键可审计主定理（全部直接定义在 [lean4/BB9/TM.lean](lean4/BB9/TM.lean) 的标准 `Int → Bool` 空白纸带语义 `StdCfg`/`StdSteps`/`stdBlank`/`HasAtLeastOnes` 上）：
- `BB9.P6_G64_standard_string`：内核 `rfl` 验证 `P6_G64` 转移表精确序列化为 `1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---`；
- `BB9.P6_G64_beats_G64`：`P6_G64` 从全 `0` 空白带停机，停机纸带至少含 `graham 64 + 1` 个不同坐标为 `1`，且停机步数严格 `> graham 64`；
- `BB9.P6_G64_halts_exceeding_G_pent3`：更强版本，停机 `1` 数与步数均严格超过 `graham (arrow 3 3 3)`。

### 3.2 零依赖独立脚本快速验证（Node.js / Rust）

无需 Lean 4，仅用 Node.js（1 秒内）即可复核全部 18 条全称有限窗口公理与 BigInt 3-adic 轨道：

```bash
node verify/symbolic_proof_p6.mjs
node verify/prove_p6_arithmetic.mjs
```

若本机有 `rustc`，亦可编译运行零依赖独立红队 Rust 验证器：

```bash
rustc -O verify/redteam_p6_g64.rs -o /tmp/redteam_p6_g64 && /tmp/redteam_p6_g64
rustc -O verify/redteam_complete_symbolic_proof.rs -o /tmp/redteam_sym && /tmp/redteam_sym
rustc -O verify/redteam_p6_full_audit.rs -o /tmp/redteam_audit && /tmp/redteam_audit
```

或直接运行 `bash verify/verify_all.sh`（自动检测 `node`、`rustc`、`lake` 并依次跑完全套验证）。

---

## 4. 阅读建议

- **人类读者首选**：请直接阅读 **[docs/PROOF_CONCISE.md](docs/PROOF_CONCISE.md)**（行文平实流畅，约 200 行讲完从机器定义到停机与 Graham 数下界的完整论证）。
- **交给外部 AI 做逐格审稿**：请使用 **[docs/BB9_G64_REVIEW_MANUSCRIPT.md](docs/BB9_G64_REVIEW_MANUSCRIPT.md)**（附全部 18 条局部转移的精确比特串、10 项核查表与 44 行内嵌零依赖自检脚本）。
- **复核形式化核心定义**：仅需人工审阅 [lean4/BB9/TM.lean](lean4/BB9/TM.lean) 前 190 行（图灵机与 `Int → Bool` 语义定义）、[lean4/BB9/Bound.lean](lean4/BB9/Bound.lean) 的 `arrow` 与 `graham` 定义（第 134–143 行）、以及 [lean4/BB9/Main.lean](lean4/BB9/Main.lean) 末尾两个顶层定理签名，再执行 `cd lean4 && lake clean && lake build`，全部中间推导即由 Lean 4 内核自动验证。
