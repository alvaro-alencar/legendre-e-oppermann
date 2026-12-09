# Projeto Esmeralda — Riemann e Legendre

Registro inicial de investigação, 9 de dezembro de 2026. Não é uma demonstração da conjectura de Legendre, nem uma reivindicação de prioridade científica sobre a prova de RH.

## 1. Proveniência e isolamento

Base histórica: commit 8d8cc1c3a961bab4c712b3829682278a9d869b65 (24/11/2025).
O notebook e README originais ficam intactos. Os manuscritos particulares não são reproduzidos nesta branch pública. O script novo é um laboratório independente.

## 2. Correções do experimento

- Para rho = beta + i gamma, 2 Re(x^rho/rho) = 2 x^beta (beta cos(gamma log x) + gamma sin(gamma log x))/(beta²+gamma²). O notebook original divide por sqrt(beta²+gamma²), o que não corresponde ao numerador.
- A fórmula explícita truncada aproxima psi_0 (meia contribuição nos saltos), não diretamente pi. A divisão por log(x) só é uma aproximação para contagem de primos.
- O notebook de 2025 configura N_START=10000, N_END=1000000, N_STEP=10000: 100 valores, não um milhão de testes contíguos.
- Zeros escolhidos de mpmath.zetazero não testam zeros hipotéticos fora da linha crítica; truncamento e arredondamento não são certificados.
- Potências de primos devem ser distinguidas de primos genuínos.

Executar: python esmeralda_audit.py --self-test
Para simulação, instalar mpmath se necessário e executar: python esmeralda_audit.py --max-n 100 --zeros 20

Resultados da execução inicial local (Python, mpmath 1.3.0):
4 testes unitários aprovados; n=2..100 (99 valores contíguos); 20 zeros fornecidos; 99/99 Legendre e 99/99 nas duas metades de Oppermann; erro absoluto médio de incremento de psi_0 = 6.460546, máximo = 39.464789. Valores em unidades de psi, não em número de primos. n=1 é trivial e tratado separadamente. Nenhuma conclusão assintótica decorre destes resultados.

## 3. Um alvo matemático verificável

Sejam a=n², b=(n+1)², h=b-a. Adote uma função fixa w(t) = exp(4-1/[t(1-t)]) para 0<t<1, zero fora. Temos 0<=w<=1, suave, positiva estritamente no interior. Esta é uma variante de trabalho, não uma alegação de novidade de kernels suaves.

K_n(x)=w((x-a)/h). Defina F_n(s)=integral K_n(x)x^(s-1) dx.
A fórmula explícita suavizada, para n>=2, dá

    S_n = sum_m Lambda(m) K_n(m)
        = F_n(1) - sum_rho F_n(rho) - sum_{k>=1} F_n(-2k),

com zeros contados com multiplicidade. K_n evita os extremos e F_n decai rapidamente na direção vertical para n fixo. A identidade deve ser formalizada com convergência e normalizações explicitadas. O termo principal M_n = h integral_0^1 w(t)dt é positivo.

Lema elementar (demonstração em texto, ainda não formalizada): não há quadrado perfeito no intervalo aberto (a,b). Para k>=3, (n+1)^(2/k)-n^(2/k)<1 pela concavidade, logo há no máximo um inteiro p cujo p^k está no intervalo. Cada contribuição log p <= log b/k. Assim a contribuição ponderada das potências próprias é no máximo

    B_n = log(b) sum_{3<=k<=floor(log_2(b-1))} 1/k = O(log n log log n).

Portanto é suficiente provar

    Re(sum_rho F_n(rho)) + sum_{k>=1} F_n(-2k) < M_n - B_n

para todo n suficientemente grande, com limiar efetivo e verificação finita do restante. A desigualdade é um ALVO em aberto, não um resultado provado.

Obstáculo: por integração por partes na variável log x, para beta em [0,1] e r fixo, a estimativa uniforme tem a escala

    |F_n(beta+i gamma)| <= C_r h a^(beta-1) (1+|gamma| h/a)^(-r).

A frequência efetiva é a/h ~ n, não uma constante. Mesmo assumindo RH, a soma absoluta até altura ~n, com N(T)=O(T log T), fornece um limite O(n log n), insuficiente para dominar o termo principal da ordem de n. A contribuição de alturas maiores exige controle uniforme das derivadas; o decaimento de um kernel fixo não implica cauda uniforme arbitrariamente pequena quando n varia. Precisamos de cancelamento ou informação adicional.

## 4. Ponte com Alpöge–Claude: referência fixada

Upstream: https://github.com/leanprover-community/riemann-hypothesis
Commit consultado: 688d8f6944c61854841576bfc958ffb9d5c25ca2.
Guia expositivo: https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/

- src/Statements.lean enuncia RH e GRH para caracteres de Dirichlet.
- src/New/Reduction/MainInequality.lean: comparação de limites de covolume, com Theorems A, B, C; star_inequality.
- src/New/Reduction/OneSidedBound.lean: Data.primeRemainder_le e eventually_primeRemainder_natCast_le. R_q(y) é uma soma ponderada de Lambda(m)(1-chi_K(d,m)) sobre m congruente a 1 mod q, com peso (1/m-1/y), menos termos esperados. O resultado é uma cota unilateral para R_q(y) de ordem y^(-1/2+epsilon), com parâmetros fixos e y suficientemente grande. NÃO é a mesma desigualdade acima para um intervalo curto.
- src/New/Reduction/Zeros/Criterion.lean: investigar a passagem da cota unilateral à não anulação.
- TASKS.md exige reservar uma tarefa e obter autorização do bot antes de trabalhar em contribuição upstream.

A pergunta de pesquisa é se algum resultado intermediário da comparação de covolumes pode admitir localização em janelas de largura ~sqrt(x), com constantes e uniformidade suficientes. Diferenciar/combinar desigualdades unilaterais não produz automaticamente uma cota para janelas curtas: é necessário provar uma transferência com controle de erros. Também não se pode concluir Legendre apenas da conclusão RH.

## 5. Próximas etapas e critérios de parada

1. Fixar o upstream no fork e auditar enunciados, axiomas e logs de verificação. Ainda não foi executado Lean localmente.
2. Formalizar o lema de potências próprias, as propriedades do kernel e a identidade suavizada.
3. Auditar o critério unilateral e as dependências da desigualdade principal; localizar cada hipótese de escala.
4. Testar janelas suavizadas com zeros de alturas crescentes e controles explícitos de truncamento; distinguir diagnóstico de certificação.
5. Provar uma desigualdade uniforme mais forte ou documentar rigorosamente por que a transferência falha.
6. Comparar com a literatura de primos em intervalos curtos, antes de reivindicar originalidade.

Sem alteração da main, sem merge, sem abertura de PR upstream, sem gasto em infraestrutura. Não confundir o símbolo de Legendre usado em caracteres quadráticos com a conjectura de Legendre sobre primos entre quadrados.
