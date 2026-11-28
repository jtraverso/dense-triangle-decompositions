# Enumeración por entropía máxima de descomposiciones en triángulos en complejos simpliciales densos

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Artículo B · Preprint 1.0 · 28 de noviembre de 2026  
DOI 10.5281/zenodo.24611007

## Resumen

Sea $G$ un grafo denso con una familia prescrita de caras triangulares y sea $S^*$ el máximo de $-\sum_T x_T\log x_T$ sobre sus descomposiciones fraccionales permitidas. Con holgura positiva fija en la región optimizada de densidad fraccional, un complejo compatible satisface $\log|\mathcal D|=S^*-2|E(G)|/3+O(n^{2-s})$ para cada $0<s<1/24$ fijo. La cota superior multiplicativa tiene error $O(n^{3/2})$ en el exponente y vale también si la fibra es vacía. Para la cota inferior reservamos aristas para la absorción, realizamos el empaquetamiento en el complejo restante y recuperamos el prefijo a partir del diseño completo. Para un empaquetamiento uniforme de $m\le n^2/100$ caras permitidas, un doble conteo da la proporción media de completaciones con error logarítmico $O(m^2/n^2)$. Sin embargo, una cara permitida individual puede pertenecer a todos los diseños.

MSC 2020: 05A16, 05B07, 05C70. Palabras clave: enumeración, descomposición fraccional en triángulos, entropía máxima, empaquetamiento voraz aleatorio.

## 1. El problema de enumeración

En el grafo completo con todas las caras permitidas, cada arista admite $n-2$ terceros vértices. Asignar peso $1/(n-2)$ a cada triángulo da peso total uno en cada arista. En un complejo general dos aristas adyacentes pueden admitir conjuntos muy distintos de terceros vértices. Para contar descomposiciones necesitamos una ponderación que satisfaga a la vez todas las ecuaciones de aristas.

Sea $G=(V,E)$ un grafo etiquetado de $n$ vértices y sea $H$ una familia de sus triángulos. Un elemento de $\mathcal D$ es un conjunto no ordenado de caras que forman una partición de $E$. Escribamos $m=|E|$ y $b=m/3$. La matriz $A$ tiene una fila por arista, una columna por triángulo permitido y entradas $A_{eT}=\mathbf1_{\{e\subset T\}}$. Para $x\ge0$ con $Ax=\mathbf1$, la suma de filas da
$$
 m=\sum_{e\in E}\sum_{T\ni e}x_T=3\sum_{T\in H}x_T .
 \tag{1}
$$
Así, $b$ es la masa de una descomposición fraccional y el número de bloques de una exacta cuando existe. Los logaritmos son naturales y $0\log0=0$. Pongamos
$$
 S(x)=-\sum_{T\in H}x_T\log x_T,\qquad
 S^*=\max\{S(x):x\ge0,\ Ax=\mathbf1\},\qquad L=A\mathbb Z^H .
 \tag{2}
$$
En el ejemplo completo, por simetría y concavidad estricta se obtiene $S^*=b\log(n-2)$. La corrección del teorema equivale a restar dos por bloque.

**Teorema 1.1.** Fijemos $\sigma>0$ y $0<s<1/24$. Supongamos $d_1,d_2\ge0$, $\delta(G)\ge(1-d_1)n$ y que cada arista $uv$ tiene a lo sumo $d_2n$ vecinos comunes $w$ tales que $uvw\notin H$. Supongamos además
$$
 d_1/(137/637)+d_2/(137/500)\le1-\sigma. \tag{3}
$$
Para todo $n$ suficientemente grande, (2) admite un maximizador estrictamente positivo. Para todo complejo de este tipo,
$$
 |\mathcal D|\le\exp\{S^*-2b+O_\sigma(n^{3/2})\}. \tag{4}
$$
Si $\mathbf1\in L$, entonces $\mathcal D\ne\varnothing$ y
$$
 \left|\log|\mathcal D|-(S^*-2b)\right|
       \le K_{\sigma,s}n^{2-s}. \tag{5}
$$
El umbral solo depende de $\sigma,s$. Las constantes son uniformes en la familia permitida, aun cuando no se prescribe ninguna simetría.

Kwan, Safavi y Wang [8, Teorema 1.7] cuentan emparejamientos perfectos en hipergrafos de Dirac mediante la entropía máxima de un emparejamiento perfecto fraccional. En uniformidad tres su corrección es $2b$. En nuestro hipergrafo de emparejamientos, los vértices son las $N=|E|$ aristas del grafo y las hiperaristas son las caras permitidas. El grado en $uv$ cuenta las caras permitidas que pasan por $uv$ y es $\Theta(n)$; el cogrado máximo de un par es uno. Las aristas disjuntas del grafo tienen cogrado cero. Así, el grado mínimo es de orden $\sqrt N$, mientras que [8] exige grado de orden $N^2$ o cogrado mínimo de pares de orden $N$. Nuestra cota inferior cuenta empaquetamientos que pueden completarse en un complejo simplicial denso con holgura fija.

Delcourt, Lesgourgues y Postle [1] estudian la factibilidad fraccional en complejos con cotas simultáneas para el grado y el cogrado ausente. El artículo A [2] da el criterio entero con la holgura de (3). El suplemento Lean común [4] identifica las declaraciones de (4) y (5). La enumeración con perfiles de color prescritos de [3] impone restricciones por tipos de bloque. Aquí cada cara puede prescribirse por separado, de modo que debemos controlar el peso maximizador incluso en vértices de enlace atípico. Usamos la compatibilidad para completar el empaquetamiento en la cota inferior. Si la fibra es vacía, (4) se cumple directamente.

## 2. Carácter difuso de los pesos maximizadores

El primer paso proporciona una ponderación factible $\nu$ acotada superior e inferiormente en cada cara permitida. Para alguna constante $C$ que dependa solo de la holgura necesitamos
$$
 (Cn)^{-1}\le\nu_T\le C/n
$$
Para obtenerla cubrimos primero una caja de demandas alrededor de $\mathbf1$ con pesos no negativos de orden $1/n$.

Sean $\sigma_0=\min(1,\sigma)$, $\tau=\sigma_0/20$, $r=\beta\sigma_0/2$ y $B_0=21/20$. Retirar a lo sumo $rn$ caras incidentes por arista deja holgura $\sigma_0/2$. La Proposición 1.2 del artículo A permite cubrir toda la caja de demandas, pues $\tau\le(\alpha\sigma_0/2)/(2+\alpha\sigma_0/2)$. En la ronda $j+1$ omitimos las caras con peso acumulado al menos dos. En cada arista, a lo sumo $jB_0/2$ caras pueden haber alcanzado ese umbral. Podemos hacer $\lfloor2rn/B_0\rfloor+1$ rondas. El peso acumulado de una cara es a lo sumo $2+B_0$; por tanto, el promedio acota cada peso por $(2+B_0)B_0/(2rn)\le12/(\sigma_0 n)$. Para obtener una ponderación inicial positiva, asignamos primero $\tau/n$ a cada cara. Esto consume a lo sumo $\tau$ de la demanda de cualquier arista. Aplicamos la estimación de la caja a la demanda restante y reponemos los pesos iniciales.

Todo peso factible pertenece a $[0,1]$. El conjunto factible compacto admite un maximizador, único por concavidad estricta. Desde un punto de la frontera, el desplazamiento hacia $\nu$ tiene derivada direccional positiva infinita en las coordenadas nulas. El maximizador $\mu$ es, pues, positivo y la estacionariedad en $\ker A$ da potenciales de arista $\lambda$ tales que
$$
 \log(n\mu_T)=\sum_{e\subset T}\lambda_e . \tag{6}
$$
La constante aditiva de la derivada puede distribuirse por igual entre las tres aristas. Si $F$ es una descomposición, entonces
$$
 \sum_{T\in F}\log(n\mu_T)
   =\sum_{e\in E}\lambda_e
   =\sum_{T\in H}\mu_T\log(n\mu_T).
 \tag{7}
$$
La primera igualdad cuenta cada arista una vez en $F$ y la segunda usa su carga fraccional unitaria. Como la masa total en ambos lados es $b$ antes de quitar el término $\log n$, resulta $-\sum_{T\in F}\log\mu_T=S^*$.

Para acotar uniformemente los potenciales del empaquetamiento usamos la entropía relativa. Para $q$ positivo definimos $D(p\|q)=\sum_T(p_T\log(p_T/q_T)-p_T+q_T)$. Con $q_T=1/n$, el término cruzado $\sum_T(\nu_T-\mu_T)\log(\mu_T/q_T)$ se anula por (6). Desarrollar las tres entropías relativas da
$$
 D(\nu\|\mu)+D(\mu\|q)=D(\nu\|q)=O_\sigma(n^2).
$$
La cota inferior de la ponderación inicial controla las partes negativas de $\log(n\mu_T)$ y $\sum n\mu_T=nb$ controla las positivas. Resulta $\sum_T|\log(n\mu_T)|=O_\sigma(n^3)$. Tomemos cubrimientos difusos $w^\pm$ de $\mathbf1\pm\tau\,\mathrm{sgn}(\lambda)$. Intercambiando las dos sumas de (6) resulta
$$
 2\tau\sum_e|\lambda_e|
   =\sum_T(w_T^+-w_T^-)\log(n\mu_T)=O_\sigma(n^2).
$$

Sea $s_u=n^{-1}\sum_{v:uv\in E}|\lambda_{uv}|$. Toda arista $uv$ se extiende a al menos $11n/20$ caras. Al excluir a lo sumo $n/8$ opciones en cada extremo, las extensiones restantes cumplen $|\lambda_{uw}|\le8s_u$ y $|\lambda_{vw}|\le8s_v$. La carga unitaria en $uv$ implica $\lambda_{uv}\le\log4+8(s_u+s_v)$. Para controlar una estrella sustituimos sus potenciales incidentes $\lambda_{uv}$ por $-8s_v$ y conservamos los potenciales en las aristas opuestas. Los pesos de comparación en la estrella son a lo sumo $4/n$. Por la cota global de los potenciales, la suma de las partes negativas de sus logaritmos tras escalar por $n$ es $O_\sigma(n^2)$. El término cruzado vuelve a anularse, ahora por las cargas unitarias en las aristas de la estrella. Se deduce primero que $D(\nu\|\mu)$ restringida a esa estrella es $O_\sigma(n)$ y después que $\sum_{T\ni u}|\log(n\mu_T)|=O_\sigma(n^2)$.

Para ver la cancelación, denotemos por $q'$ los pesos de comparación y pongamos $\xi_v=-8s_v-\lambda_{uv}$. En una cara $uvw$ solo cambian dos potenciales incidentes. Así,
$$
 \begin{aligned}
 \sum_{uvw\in H}(\nu_{uvw}-\mu_{uvw})\log(q'_{uvw}/\mu_{uvw})
 &=\sum_{v\in N(u)}\xi_v
       \sum_{w:\,uvw\in H}(\nu_{uvw}-\mu_{uvw})\\
 &=\sum_{v\in N(u)}\xi_v(1-1)=0.
 \end{aligned}
$$
A la izquierda cada cara sin ordenar que contiene al vértice fijo $u$ se cuenta una vez y su logaritmo del cociente es $\xi_v+\xi_w$. A la derecha, sus dos contribuciones aparecen en las filas de sus respectivas aristas. Las dos cargas unitarias corresponden a $\nu$ y a $\mu$. La suma no involucra ninguna carga de $q'$.

En el enlace de $u$, pongamos $l_v=\lambda_{uv}$. En cada triángulo $vwz$ del enlace se cumple $2|l_v|\le|l_v+l_w|+|l_v+l_z|+|l_w+l_z|$. El grado mínimo del enlace es al menos $11n/20$, por lo que cada $v$ aparece en $\Omega(n^2)$ triángulos ordenados del enlace, mientras que cada arista aparece $O(n)$ veces. Sumando se acota $\sum_v|l_v|$ por $O(1/n)\sum_{vw}|l_v+l_w|$. Por (6), la estimación de la estrella y la suma global sobre aristas opuestas dan $O_\sigma(n^2)$ para esta última suma. Así, todo $s_u$ está acotado. La cota superior para $\lambda_{uv}$ es ahora uniforme, digamos $U$. Como la carga unitaria es suma de a lo sumo $n$ términos, (6) también da $\lambda_{uv}\ge-2U$. En particular,
$$
 e^{-6U}/n\le\mu_T\le W/n,\qquad W=e^{3U}. \tag{8}
$$

## 3. Exposición de una descomposición uniforme

Linial y Luria [5] usaron la entropía para acotar superiormente el número de sistemas triples de Steiner. Kahn [9, Teorema 4.2] da una desigualdad general de entropía para emparejamientos. El cálculo siguiente da un coeficiente explícito para nuestro hipergrafo de incidencia. En el complejo completo, el término principal del logaritmo es $b(\log(n-2)-2)$, en concordancia con la enumeración asintótica de Keevash [6, Teorema 2.2]. Para aplicar el argumento a un complejo prescrito comparamos cada elección con el peso de su propia cara.

Cuando la fibra no es vacía, elegimos una descomposición uniforme, asignamos prioridades uniformes independientes a las aristas y revelamos sus bloques en orden decreciente de prioridad. Solo la primera arista de cada bloque contribuye la entropía condicional de su elección. En ella comparamos la ley condicional con los pesos $\mu_T$ restringidos a los candidatos aún disponibles y renormalizados. La no negatividad de la entropía relativa acota el costo por el logaritmo negativo del peso del bloque elegido más el logaritmo de la masa disponible. Por (7), la suma de los primeros términos es exactamente $S^*$.

Condicionamos respecto de una descomposición fija y de que una arista dada tenga prioridad $t$, antes de comprobar si es la primera de su bloque. Las otras dos aristas del bloque tienen prioridades menores que $t$ con probabilidad $t^2$. Una cara alternativa por dicha arista tiene sus otras dos aristas en bloques distintos de la descomposición fija. En cada uno, las tres prioridades deben ser menores que $t$, lo que impone seis pruebas independientes por debajo de $t$. Ambos bloques son disjuntos en aristas del bloque elegido. Condicionado a que la arista revele su bloque, la masa esperada de candidatos es, pues, a lo sumo $W/n+t^6$: el bloque elegido aporta a lo sumo $W/n$ y los demás pesos suman a lo sumo uno. La desigualdad de Jensen da
$$
 \log|\mathcal D|\le S^*+m I(c),\qquad
 I(c)=\int_0^1 t^2\log(t^6+c^2)\,dt,\qquad c=\sqrt{W/n}.
 \tag{9}
$$
![Figura 1. El triángulo sin sombrear es una alternativa al bloque sombreado sobre la arista que se revela. Sus otras dos aristas están en bloques sombreados distintos; cada uno aporta tres pruebas de prioridad.](figures/exposure.pdf)

En la Figura 1, condicionar a que $uv$ revele su bloque fija solo las dos comparaciones en $uvx$. Para la alternativa $uvw$, las seis comparaciones se efectúan en $uwp$ y $vwq$. Solo se requiere independencia dentro de la prueba de cada candidato. Después, por linealidad de la esperanza, se suman sus pesos.

Sustituimos $u=t^3$, de modo que $3t^2dt=du$. Integrando se obtiene
$$
 \begin{aligned}
 3I(c)&=\int_0^1\log(u^2+c^2)\,du\\
      &=\log(1+c^2)-2+2c\arctan(1/c).
 \end{aligned}
$$
La función $2c\arctan c-\log(1+c^2)$ se anula en cero y tiene derivada $2\arctan c$. Por tanto, $\log(1+c^2)\le2c\arctan c$. Con $\arctan c+\arctan(1/c)=\pi/2$ se obtiene $3I(c)\le-2+\pi c$. Finalmente, $2m\le n^2$, por lo que
$$
 m I(c)\le-\tfrac23m+\tfrac{\pi\sqrt W}{6}n^{3/2}.
$$
Al exponenciar resulta (4). La corrección $-2b$ procede del valor de la integral en $c=0$.

## 4. La reserva y la evolución del empaquetamiento voraz

Para la cota inferior supongamos $\mathbf1\in L$. El artículo A proporciona una descomposición y un absorbedor permitido para restos compatibles. Elegimos la reserva $X$ y su absorbedor $A_0$ en el complejo original a escala $n^{1-\zeta}$. Sea $J$ el complejo obtenido al suprimir sus aristas y sea $b_J=|E(J)|/3$. La instalación da $\Delta(X\cup A_0)=O_\sigma(n^{1-\zeta})$. Cada arista original $uv$ tiene al menos $n^{1-2\zeta}/4$ terceros vértices permitidos cuyas otras dos aristas pertenecen a $X$. Usaremos los exponentes
$$
 s<\zeta,\qquad 2\zeta<a<\chi<\tfrac12-(5+\delta)a-\beta',
 \qquad \delta,\beta'>0. \tag{10}
$$
Para cada $s<1/24$ elegimos $2s<a<1/12$ y luego $\zeta$ entre $s$ y $a/2$. Como $6a<1/2$, unos $\delta,\beta'$ positivos suficientemente pequeños dejan espacio para $\chi$. La Tabla 1 indica dónde se usa cada desigualdad estricta.

| Cantidad | Escala | Uso |
| --- | --- | --- |
| Fracción de aristas restantes | $n^{-a}$ | Detiene el empaquetamiento mientras aún se pueden controlar las cargas. |
| Error relativo de carga | $n^{-\chi}$ | Con $\chi>a$, el error en las estrellas cabe en el grado residual. |
| Candidatos por arista residual | $\Omega(n^{1-2\zeta})$ | Domina el grado residual $O(n^{1-a})$. |
| Grado máximo eliminado | $O(n^{1-\zeta})$ | Permite transferir la entropía con $s<\zeta$. |

Tabla 1. El orden común $n$ es el número original de vértices. Eliminar la reserva cambia tanto el número de aristas como la masa fraccional.

**Lema 4.1 (entropía tras la eliminación).** Supongamos que el complejo tiene holgura fija $\sigma>0$. Eliminemos un conjunto de aristas de grado máximo $d=o(n)$ y conservemos todas las caras que sobreviven para formar $J$. Entonces
$$
 (S_C^*-b\log n)-(S_J^*-b_J\log n)\le C_\sigma nd.
$$

**Demostración.** El subcomplejo pierde a lo sumo $d$ vecinos por vértice. Entre los vecinos comunes conservados hereda exactamente las caras permitidas originales. Sus déficits pueden tomarse como $(d_1+d/n,d_2)$, con una pérdida de solo $d/(\alpha n)$ en (3). Para $n$ grande esta pérdida es menor que $\sigma_0/2$, y (8) vuelve a aplicarse al maximizador sobre $J$ con las constantes correspondientes a la mitad de la holgura.

Cada arista conservada pierde a lo sumo $2d$ caras incidentes y cada peso original es a lo sumo $W/n$ por (8). Su carga faltante es a lo sumo $2Wd/n$. Una discrepancia nula no requiere corrección. Para una discrepancia con signo no nula $z$ en $J$ tomamos cubrimientos acotados de $\mathbf1\pm\tau' z/\|z\|_\infty$ con la holgura restante, los restamos y reescalamos por $\|z\|_\infty/(2\tau')$. La corrección de cada peso es $O_\sigma(d/n^2)$ y conserva la positividad para $n$ grande. En el intervalo de pesos resultante la derivada de $-x\log(nx)$ está acotada; por ello, corregir $O(n^3)$ caras cuesta $O_\sigma(nd)$. Cada una de las $O(n^2d)$ caras perdidas aporta entropía normalizada $O_\sigma(1/n)$. El cubrimiento corregido es factible en $J$. Su entropía normalizada difiere de la del maximizador original a lo sumo en $O_\sigma(nd)$, lo que prueba el lema. $\square$

Para volver al objetivo de enumeración usamos
$$
 (S_C^*-2b)-(S_J^*-2b_J)
 =[(S_C^*-b\log n)-(S_J^*-b_J\log n)]
        +(b-b_J)(\log n-2).
$$
El lema acota la primera diferencia y $0\le b-b_J\le nd/6$.

En la reserva del artículo A, Lema 6.1, se tiene $d=\Delta(X\cup A_0)=O_\sigma(n^{1-\zeta})$. La identidad anterior acota la pérdida del objetivo sin normalizar $S^*-2b$ por $O_\sigma(n^{2-\zeta}\log n)$.

Keevash [6, Sección 2] cuenta historias de eliminación de triángulos hasta un tiempo de parada y las completa. Kwan, Safavi y Wang [8, Sección 4] usan un proceso voraz con pesos fraccionales. Aquí usamos los pesos del maximizador exacto sobre $J$. En cada paso elegimos un triángulo disponible $T$ con probabilidad $\psi_T/Z_i$, donde $Z_i$ es la suma de los pesos disponibles. Tras $i$ pasos ponemos $m_i=b_J-i$, $p_i=m_i/b_J$ y $k_i=p_i^2$. Para que una arista libre conserve un bloque candidato deben sobrevivir las otras dos aristas, de donde proviene la escala $k_i$. Sean $d_e$ su peso incidente disponible y $y_e=d_e/k_i-1$. Congelamos $y_e$ cuando $e$ queda cubierta y detenemos todos los procesos en el primer fallo del control de carga. El horizonte previsto es $t=\lfloor b_J(1-n^{-a})\rfloor$, de modo que $p_t=n^{-a}+O(n^{-2})$. La parada ocurre en el primer estado sin triángulo disponible o con $|y_e|>\gamma$ en una arista libre, para un $\gamma>0$ fijo y pequeño. En los pasos activos se tiene
$$
 Z_i=m_i k_i(1+\bar y_i)
$$
pues quedan $3m_i$ aristas libres, cada triángulo disponible se cuenta tres veces y $\bar y_i$ es la desviación relativa media entre las aristas libres.

Sea $U_i$ la máxima desviación relativa absoluta entre las aristas, incluidos los valores congelados. Todas las esperanzas siguientes son condicionales a la historia hasta el paso actual. Pongamos $h=1/m_i$, $k=k_i$, $R=(1-h)^{-2}$ y $u=d_e$. Para una arista activa definimos
$$
 \theta_e=\frac{\sum_{T=\{e,f,g\}}\psi_T(y_f+y_g)}u,\qquad
 w_e=\frac{\sum_{T\ni e}\psi_T^2}u,\qquad Q_e=u/Z_i ,
$$
donde sumamos sobre las caras disponibles y $\{e,f,g\}$ denota sus tres aristas. Si desaparece $e$, se congela su proceso. Sea $L_e$ el peso incidente perdido si sobrevive, con $L_e=0$ si desaparece. Una cara disponible que pasa por $e$ se pierde al elegir otra cara por $f$ o $g$. La linealidad del hipergrafo de incidencia permite contar cada una una sola vez, de modo que
$$
 \mathbb E L_e=\frac1{Z_i}\sum_{T=\{e,f,g\}}\psi_T(d_f+d_g-2\psi_T)
              =\frac{uk}{Z_i}(2+\theta_e-2w_e/k).
$$
Si sobrevive, la siguiente normalización es $k/R$. Por tanto,
$$
 \mathbb E\Delta Y_e=(R-1)(1+y_e)(1-Q_e)-R\,\mathbb E L_e/k .
$$
Sustituimos $R-1=R(2h-h^2)$ y $Z_i=m_i k(1+\bar y_i)$. Las dos constantes de primer orden se cancelan y queda
$$
 \frac{\mathbb E\Delta Y_e}{R(1+y_e)}
 =\frac{h(2\bar y_i-\theta_e)}{1+\bar y_i}
   +\frac{2h w_e}{k(1+\bar y_i)}-h^2-(2h-h^2)Q_e .
$$
Si el control activo es $\gamma$, se cumple $|2\bar y_i-\theta_e|\le4U_i$, $w_e\le W/n$ y $Q_e=O(1/m_i)$. Elegimos $\gamma$ pequeño y la masa restante mínima suficientemente grande para que $4R(1+\gamma)/(1-\gamma)\le4+\delta$. Resulta la cota de deriva $(4+\delta)U_i/m_i+O(1/(nm_i k_i)+1/m_i^2)$.

Una cara elegida destruye a lo sumo tres caras candidatas en una arista $e$ que sobrevive, de modo que $0\le L_e\le3W/n$ y $\mathbb E L_e^2\le(3W/n)\mathbb E L_e$. Con la identidad anterior el segundo momento de un paso es a lo sumo $O(m_i^{-2}+(nm_i k_i)^{-1})$. Ahora $k_i=(m_i/b_J)^2$, por lo que sumar $b_J^2/m_i^3$ hasta el horizonte da $O(n^{2a})$. La suma de $m_i^{-2}$ da $O(n^{-2+a})$. La cota de varianza resultante es $V=O(n^{-1+2a})$ y la de los saltos es $J_0=O(n^{-1+2a})$ por $1/(nk_i)+1/m_i$. Con $v_n=n^{-1/2+a+\beta'}$, el exponente de Freedman $v_n^2/(2(V+J_0v_n))$ es al menos una constante por $n^{2\beta'}$. Esta estimación es incondicional para el proceso con parada predecible. La unión sobre a lo sumo $n^2$ aristas sigue teniendo probabilidad de fallo tendiente a cero.

La suma de los restos de deriva es $O(n^{-1+2a}+n^{-2+a})=o(v_n)$. En el suceso simultáneo de control de las martingalas obtenemos, pues,
$$
 U_j\le 2v_n+(4+\delta)\sum_{i<j}U_i/m_i,\qquad
 \sum_{i<t}1/m_i=a\log n+O(1).
$$
Iterar la primera desigualdad multiplica $v_n$ a lo sumo por una constante por $n^{(4+\delta)a}$. La condición (10) sitúa el resultado por debajo de $n^{-\chi}$. Esto vale también en el primer cruce del umbral, así que el proceso alcanza el horizonte previsto en el suceso simultáneo. Para la estrella, sea $l_i$ el grado residual en un vértice fijo y detengamos su martingala en cuanto el error actual de carga supere $n^{-\chi}$. Cada cara elegida por el vértice elimina dos aristas de la estrella. La suma de las cargas disponibles de la estrella cuenta esa cara dos veces. La disminución media condicional en un paso activo es, pues,
$$
 \frac{\sum_{e\ \mathrm{libre\ en\ la\ estrella}}d_e}{Z_i}
  =\frac{l_i}{m_i}+O(n^{1-\chi}/m_i).
$$
La disminución vale cero o dos. Su segundo momento condicional es el doble de su media. La varianza predecible es $O(n\sum_{i<t}1/m_i)=O(n\log n)$ y los saltos están acotados. La desigualdad de Freedman con umbral $n^{1/2+\eta}$ para cualquier $0<\eta<1/2-a$ fijo acota la máxima fluctuación de la martingala simultáneamente en las $n$ estrellas con probabilidad tendiente a uno. Las estimaciones corresponden a los procesos detenidos.

En el suceso de control de cargas no se activa la parada más estricta de las estrellas antes del horizonte. La recurrencia de $l_i$ tiene factor $1-1/m_i=m_{i+1}/m_i$. Al iterar hasta el paso $j$, el incremento de martingala del paso $i$ recibe peso $m_j/m_{i+1}$. Los pesos crecen con $i$ y pertenecen a $[0,1]$. Por sumación por partes, el término acumulado de martingala está acotado por dos veces el máximo absoluto de sus sumas parciales. El error total de deriva es $O(n^{1-\chi}\log n)$ y el término inicial es $l_0m_t/b_J=O(n^{1-a})$. Como $a<\chi$ y $1/2+\eta<1-a$, el grado residual es $O(n^{1-a})$. Los sucesos simultáneos de cargas y estrellas producen historias ordenadas buenas de probabilidad total al menos $1/2$ para $n$ grande. En estas historias,
$$
 Z_i=b_Jp_i^3(1+O(n^{-\chi})). \tag{11}
$$

## 5. Recuperación del prefijo a partir de la completación

**Lema 5.1 (cubrimiento de las aristas residuales).** Sea la reserva disjunta en aristas del grafo residual. Supongamos que cada arista residual $e=uv$ tiene al menos $K$ candidatos $w$ para los que $uvw$ está permitida y $uw,vw$ están en la reserva. Si el grado máximo residual es $D$ y $K\ge32D$, las aristas residuales pueden cubrirse con triángulos que usen aristas distintas de la reserva.

**Demostración.** Para cada arista residual $e$ elegimos independiente y uniformemente un vértice auxiliar $W_e$ entre sus candidatos. Sea $p_{ef}$ la probabilidad de que dos elecciones usen una arista común de la reserva. Condicionemos en $W_e=w$ para $e=uv$. A lo sumo $2D$ aristas $f$ comparten un extremo con $e$. Cada una solo puede entrar en conflicto si elige $w$, con probabilidad a lo sumo $1/K$. Una arista disjunta $f$ solo puede entrar en conflicto si contiene $w$ y elige $u$ o $v$, lo que da a lo sumo $D$ posibilidades con costo $2/K$. Por tanto, $\sum_f p_{ef}\le4D/K$. Asignamos a cada suceso de conflicto la variable $2p_{ef}$ del lema local. Sus vecinos comparten una elección en $e$ o $f$, de modo que la suma de sus variables es a lo sumo $16D/K\le1/2$ cuando $K\ge32D$. El producto de sus complementos es entonces al menos $1/2$. El lema local asimétrico da una elección sin conflictos. $\square$

Para cada prefijo bueno, (10) da $K\ge32D$ para $n$ grande. Al restar del indicador original el prefijo, los triángulos del cubrimiento y una descomposición de base del absorbedor, se ve que la reserva no usada es compatible con el retículo. El absorbedor la completa. Una cara del cubrimiento usa dos aristas de $X$; toda cara de la partición final del absorbedor tiene sus aristas en $A_0\cup X$. Ninguna de ellas puede ser cara de $J$. Así, las caras del diseño final enteramente en $J$ recuperan exactamente el prefijo sin ordenar. Cada diseño completo representa a lo sumo $t!$ historias ordenadas, aun si un prefijo admite varias completaciones.

**Conclusión de la demostración del Teorema 1.1.** Para un prefijo ordenado $\pi=(T_1,\ldots,T_t)$, sea $P$ su conjunto de caras sin ordenar. Su probabilidad admite la factorización exacta
$$
 -\log\Pr(\pi)=-\sum_{T\in P}\log\psi_T+\sum_{i<t}\log Z_i .
 \tag{12}
$$
Usamos (6) en $J$ para comparar la primera suma con $S_J^*$. Cada arista cubierta aparece una vez en la suma de sus potenciales. Quedan $3(b_J-t)$ aristas sin cubrir, de potencial acotado, y la normalización cuesta $(b_J-t)\log n$. Como $b_J-t=O(n^{2-a})$, el primer término de (12) es $S_J^*+O_\sigma(n^{2-a}\log n)$. La ecuación (11) evalúa el segundo término como
$$
 t\log b_J+3\sum_{i<t}\log p_i+O(t n^{-\chi}).
$$
Las historias buenas tienen probabilidad al menos $1/2$. El inverso de la máxima probabilidad de una de ellas da una cota inferior para su número salvo un factor dos. Dividimos por $t!$ para olvidar el orden. Las dos contribuciones restantes son
$$
 \begin{aligned}
  \sum_{i<t}\log p_i &=-b_J+O(n^{2-a}\log n),\\
  t\log b_J-\log(t!) &= b_J+O(n^{2-a}\log n).
 \end{aligned}
$$
Para la primera comparamos la suma con $b_J\int_0^1\log p\,dp=-b_J$ y acotamos el intervalo omitido de longitud $O(n^{-a})$. La segunda es la estimación de Stirling con $b_J-t=O(n^{2-a})$. El coeficiente tres de (11) y el único factorial dan $-3b_J+b_J=-2b_J$. Por tanto,
$$
 \log|\mathcal D|\ge S_J^*-2b_J-O_{\sigma,s}(n^{2-a}\log n)
                 \ge S^*-2b-O_{\sigma,s}(n^{2-\zeta}\log n).
$$
Como $s<\zeta$, el último error es $O_{\sigma,s}(n^{2-s})$. Junto con (4), esto prueba (5). $\square$

## 6. Triángulos prescritos

Sean $P$ un empaquetamiento de triángulos permitidos y $E_P$ la unión de sus aristas. Eliminamos esas aristas y conservamos las caras soportadas por el grafo restante para obtener $J$. Retirar $P$ de una completación da un diseño exacto de $J$; añadir $P$ es la operación inversa. Para $d=\Delta(E_P)$, los parámetros residuales son $d_1+d/n,d_2$. En efecto, cada vértice pierde a lo sumo $d$ vecinos y una cara ausente en un vecino común conservado ya faltaba antes. Así, $d\le\alpha\sigma n/2$ deja holgura al menos $\sigma/2$.

Supongamos además $\mathbf1_{E(J)}\in L(J)$. Para un complejo obtenido ampliando una base de índice dos, la Sección 8.1 del artículo A comprueba esta condición mediante el carácter original y las caras impares que sobreviven. Aplicando (5) a $J$ y usando $|E(J)|=|E|-3|P|$ se obtiene
$$
 \log|\{D\in\mathcal D:P\subseteq D\}|
 = S^*(J)-2(b-|P|)+O_{\sigma,s}(n^{2-s}).
$$
En el programa fraccional original, imponer $x_T=1$ en $P$ fuerza peso cero en toda otra cara que comparta una arista con $E_P$. Las ecuaciones de carga unitaria restantes son exactamente las de $J$. Las variables fijadas contribuyen entropía cero, de modo que $S^*(J)$ es también el óptimo fraccional condicionado. El error conserva la escala del conteo global.

Incluso un número lineal de prescripciones puede impedir la completación en el complejo completo. Para $n\equiv1,3\pmod6$, $n\ge7$, fijemos $v,x,y$ y emparejemos los demás vértices. Prescribimos $vab$ para cada par $ab$ y además $xyw$ para un vértice emparejado $w$. Estos $(n-1)/2$ bloques son disjuntos en aristas. En $v$ solo quedan $vx,vy$, de modo que el bloque que los cubriera sería $vxy$. Pero su arista $xy$ ya está usada.

## 7. Estimaciones locales de la proporción de completaciones

El error de la Sección 6 puede exceder el cambio en el logaritmo del conteo al prescribir un número lineal de triángulos. Se obtiene una estimación más fina al especificar cómo se muestrea la prescripción. Sean $H_0=|H|$, $b=|E|/3$ y $\mathcal P_m$ los empaquetamientos no ordenados de $m$ triángulos permitidos. Dos triángulos de un empaquetamiento pueden compartir un vértice. Elegimos $P$ uniformemente en $\mathcal P_m$ y, de forma independiente, $D$ uniformemente entre los diseños completos.

**Proposición 7.1.** A holgura positiva fija en un complejo compatible, para todo entero $0\le m\le n^2/100$ y todo $n$ suficientemente grande,
$$
 \log\mathbb E_P\,\Pr_D(P\subseteq D)
 =m\log(b/H_0)+O(m^2/n^2).
$$

**Demostración.** Contemos los pares $(P,D)$ con $P\subseteq D$. Fijado $D$, cualesquiera $m$ de sus $b$ bloques forman uno de estos $P$. Dividiendo por los números de elecciones de $P$ y de $D$ resulta
$$
 \mathbb E_P\,\Pr_D(P\subseteq D)=\frac{\binom bm}{|\mathcal P_m|}.
$$
Tras $i$ elecciones ordenadas hay $3i$ aristas usadas. Cada arista pertenece a lo sumo a $n-2$ caras. El número de opciones para el bloque siguiente está entre $H_0-3i(n-2)$ y $H_0$, de donde
$$
 \prod_{i=0}^{m-1}(H_0-3i(n-2))\le m!|\mathcal P_m|\le H_0^m.
$$
El grado mínimo da $b\ge n^2/8$ y cada arista pertenece al menos a $11n/20$ caras. Al sumar sobre las aristas obtenemos $H_0\ge(11n/20)b$. Así, $m\le n^2/100$ implica $i/b\le 8/100$ y $3i(n-2)/H_0\le24/55<1/2$. La desigualdad $-2x\le\log(1-x)\le0$ acota el error logarítmico al sustituir $m!\binom bm$ por $b^m$ y $m!|\mathcal P_m|$ por $H_0^m$. En ambos casos los errores suman $O(m^2/n^2)$. Esto prueba la estimación. $\square$

Por (1), los pesos de las caras en cualquier descomposición fraccional tienen masa total $b$. Por tanto, $b/H_0$ es su media aritmética sobre las caras permitidas. El error logarítmico está acotado para $m=O(n)$ y tiende a cero para $m=o(n)$.

Para una prescripción fija puede faltar una relación de esta precisión con los pesos fraccionales individuales. En el ejemplo posterior al Corolario 8.2 del artículo A, todo diseño usa una cara particular $T$. Su marginal es uno, mientras que (8) acota por $W/n$ su peso de entropía máxima. La discrepancia persiste tras prescribir un número lineal de caras disjuntas en vértices y ajenas a $T$. Las elegimos en un mismo diseño. Después de $i$ elecciones, los vértices ya usados y los de $T$ excluyen a lo sumo $(3i+3)(n-1)/2$ bloques, mientras que el diseño tiene al menos $(1-d_1)n^2/6$ bloques. Podemos, pues, elegir $\lfloor cn\rfloor$ para cualquier $0<c<(1-d_1)/9$ fijo. Las prescripciones $P$ y $P\cup\{T\}$ dejan restos compatibles y grado máximo eliminado dos. Sus completaciones son exactamente las mismas. Esto descarta una cota uniforme de orden $1/n$ para un solo paso bajo estas hipótesis. Sigue abierto el problema de una estimación logarítmica puntual para todo un empaquetamiento fijo de tamaño lineal en un complejo mixto general.

En el complejo completo, la simetría permite aplicar un conteo de emparejamientos a una prescripción fija. Supongamos que $P$ consta de $r$ ternas disjuntas en vértices. Hay $M=n!/((n-3r)!6^r r!)$ prescripciones de este tipo. Si $N_r(D)$ cuenta los emparejamientos de $r$ bloques disjuntos en vértices de $D$, por reetiquetado resulta $\Pr(P\subseteq D)=\mathbb E_D N_r(D)/M$. Tang y Zhao [7, Teorema 1.3] acotan $N_r(D)$ alrededor de $M/(n-2)^r$. Su estimación para emparejamientos pequeños vale para $r\le m_0/3$, donde $m_0=\lfloor n/3\rfloor$ acota el número de ternas disjuntas sobre $n$ vértices. Se obtiene
$$
 \log\Pr(P\subseteq D)=-r\log(n-2)+O(r^3/n^2),
 \qquad 0\le r\le\lfloor n/3\rfloor/3
$$
para $n\equiv1,3\pmod6$, $n\ge3$. Este argumento de simetría requiere un complejo completo y bloques prescritos disjuntos en vértices. Lee [10] estudia estadísticas de emparejamientos con actividad común en hipergrafos de incidencia regulares, incluidos diseños parciales. En la Sección 8 estudiamos la variación del objetivo fraccional para un empaquetamiento prescrito en un complejo mixto.

## 8. Costo fraccional de una prescripción fija

La Sección 6 identifica el problema exacto de enumeración residual. Podemos comparar directamente su objetivo fraccional con el del complejo original. Escribamos $\Phi(X)=S^*(X)-2|E(X)|/3$ para un complejo $X$. Sean $P$ un empaquetamiento prescrito, $d_v$ el grado de $v$ en sus aristas usadas y $\mu$ la ponderación maximizadora en el complejo original $C$.

**Proposición 8.1.** Si $C$ y el resto $J$ tienen holgura positiva fija en (3), entonces
$$
 \left|\Phi(J)-\Phi(C)-\sum_{T\in P}\log\mu_T\right|
   \le \frac{C_\sigma}{n}\sum_v d_v^2.
$$

**Demostración.** Sea $m_P=|P|$. Denotemos por $u$ la restricción de $\mu$ a las caras conservadas, por $\psi$ el maximizador en $J$ y por $\ell$ el peso $\mu$ total de las caras perdidas. Las masas son $\sum_T u_T=b-\ell$ y $\sum_T\psi_T=b-m_P$. Extendemos $\psi$ con peso uno en $P$ y cero en las otras caras perdidas. Así cubrimos exactamente las demandas originales. Al sumar los potenciales originales contra este cubrimiento obtenemos el mismo valor que al sumarlos contra $\mu$. Por tanto, $-\sum_{T\in J}\psi_T\log u_T=S^*(C)+\sum_{T\in P}\log\mu_T$. Desarrollando la entropía relativa de la Sección 2 resulta
$$
 \Phi(J)-\Phi(C)-\sum_{T\in P}\log\mu_T=3m_P-\ell-D(\psi\|u).
$$
Cada arista eliminada lleva peso uno. Una cara perdida contada $k$ veces en esta suma tiene multiplicidad en exceso $k-1\le\binom{k}{2}$. Dos aristas eliminadas en una cara se encuentran en un vértice y determinan esa cara. Por (8) resulta
$$
 0\le 3m_P-\ell\le \frac{W}{n}\sum_v\binom{d_v}{2}.
$$

Sea $z=\mathbf1-A_Ju$ la carga faltante de las aristas restantes. Una cara perdida que pasa por una arista conservada $vw$ usa una arista eliminada incidente en $v$ o $w$. Por tanto, $z_{vw}\le W(d_v+d_w)/n$ y $\|z\|_2^2\le (2W^2/n)\sum_v d_v^2$.

Necesitamos también una cota inferior para $A_JA_J^\top$. Para un vector real $x$ sobre las aristas restantes, la parte diagonal de $\|A_J^\top x\|_2^2$ es al menos $(1-2d_1'-d_2)n\|x\|_2^2$, donde $d_1'$ es el déficit de grado empleado para $J$. En la estrella de $v$, la suma completa de términos cruzados vale $(\sum_i x_{vi})^2-\sum_i x_{vi}^2$. Para cada arista incidente $vi$, a lo sumo $(d_1'+d_2)n$ otras aristas $vj$ de esa estrella carecen de la cara $vij$. La desigualdad $2|x_{vi}x_{vj}|\le x_{vi}^2+x_{vj}^2$ controla los términos omitidos. Al sumar sobre las estrellas se cuenta dos veces el cuadrado de cada coordenada de arista. Resulta
$$
 \|A_J^\top x\|_2^2\ge[(1-4d_1'-3d_2)n-2]\|x\|_2^2
                      \ge \kappa n\|x\|_2^2
$$
para alguna constante absoluta positiva $\kappa$ y $n$ suficientemente grande, por la Tabla 3 del artículo A.

Finalmente, $\log(\psi_T/u_T)=(A_J^\top\theta)_T$ para la diferencia $\theta$ de los potenciales nuevos y antiguos sobre $J$. Ambos pesos valen al menos $c_\sigma/n$; por ello la derivada de la exponencial entre sus logaritmos es al menos $c_\sigma/n$. Obtenemos
$$
 \begin{aligned}
 D(\psi\|u)+D(u\|\psi)
 &=\sum_{T\in J}(\psi_T-u_T)(A_J^\top\theta)_T=\langle z,\theta\rangle\\
 &\ge (c_\sigma/n)\|A_J^\top\theta\|_2^2
 \ge c_\sigma\kappa\|\theta\|_2^2 .
 \end{aligned}
$$
La desigualdad de Cauchy da $D(\psi\|u)\le\|z\|_2^2/(c_\sigma\kappa)$. Ambos términos del miembro derecho en la identidad de entropía son no negativos antes de la resta. Las cotas anteriores dan la afirmación. $\square$

Para $O(n)$ triángulos prescritos disjuntos en vértices se tiene $\sum_v d_v^2=12m_P$ y el error fraccional está acotado. Para identificar qué falta para una estimación puntual del conteo, escribamos $R(X)=\log|\mathcal D(X)|-\Phi(X)$ cuando $X$ sea compatible. La biyección por eliminación da entonces
$$
 \log\Pr(P\subseteq D)
 =\sum_{T\in P}\log\mu_T+R(J)-R(C)
       +O_\sigma\!\left(n^{-1}\sum_v d_v^2\right).
$$
Esta identidad vale para $C$ y $J$ compatibles. Hay que controlar la diferencia de los restos a la escala de la prescripción. Los errores por separado en (5) son demasiado grandes a esa escala.

**Lema 8.2 (aristas de soporte pequeño).** Fijemos $\sigma>0$. Para todo $n$ suficientemente grande y todo complejo compatible que satisfaga (3), sea $S$ el conjunto de aristas que pertenecen a lo sumo a $\lfloor\beta\sigma n/2\rfloor$ caras que aparecen en algún diseño, con $\beta=137/500$. Entonces $|S|\le3$. Si $S$ no es vacío, hay una cara que aparece en algún diseño y contiene todas las aristas de $S$.

**Demostración.** Diremos que una cara tiene soporte si aparece en algún diseño. Elegimos entre una y cuatro aristas distintas de $S$ y prohibimos la unión de sus caras con soporte. En una arista elegida, cada cara prohibida que pasa por ella pertenece a su soporte. En cualquier otra arista, cada arista elegida aporta a lo sumo una cara prohibida, pues dos aristas determinan a lo sumo un triángulo. Para $n$ grande se aplica el presupuesto de eliminación del Corolario 8.2 del artículo A. Existe un diseño que usa a lo sumo una cara prohibida y esta debe contener todas las aristas elegidas. Cuatro son imposibles. Cuando hay a lo sumo tres, todas pertenecen a una misma cara con soporte. $\square$

**Proposición 8.3 (obstrucción logarítmica).** Existen $\sigma,c>0$ fijos y complejos compatibles $C$ de orden arbitrariamente grande, con holgura al menos $\sigma$, que admiten dos empaquetamientos $P_1,P_2$ de bloques disjuntos en vértices, cada uno de tamaño $\lfloor cn\rfloor+1$ y con resto compatible $J_i$. Para el diseño uniforme $D$,
$$
 \max_{i=1,2}\left|\log\Pr(P_i\subseteq D)-\big(\Phi(J_i)-\Phi(C)\big)\right|
 \ge \tfrac12\log n-O(1).
$$
La misma cota vale si la predicción es $\sum_{T\in P_i}\log\mu_T$.

**Demostración.** Tomemos la familia de la Sección 7 del artículo A con un número fijo de partes y una cara impar $T$ restaurada como en el Corolario 8.2. Prescribimos un prefijo común $Q$ de $\lfloor cn\rfloor$ bloques disjuntos en vértices y ajenos a $T$ dentro de un diseño, con $c$ pequeño respecto de la holgura. El resto sigue siendo compatible y obliga a usar $T$. Sus tres aristas tienen soporte unitario, por lo que cualquier otra arista tiene un número lineal de caras con soporte. Elegimos una arista sin vértices en $Q$ ni en $T$. Si $c$ es suficientemente pequeño, un número lineal de sus caras con soporte evita también todos esos vértices. Sus probabilidades condicionales suman a lo sumo uno. Alguna de esas caras $S$ tiene, pues, probabilidad condicional positiva $O_\sigma(1/n)$. Las prescripciones $Q\cup\{T\}$ y $Q\cup\{S\}$ tienen igual tamaño y grado máximo eliminado dos. El cociente de sus probabilidades es de orden al menos $n$, mientras que por (8) el cociente de sus productos de pesos fraccionales está acotado. Al restar los logaritmos predichos se cancela el prefijo común. La diferencia observada es al menos $\log n-O(1)$ y la predicha está acotada. La desigualdad triangular da el factor $1/2$ para la predicción basada en los pesos. En cada empaquetamiento $\sum_v d_v^2=12|P_i|=O(n)$; por la Proposición 8.1 cada predicción cambia a lo sumo en una constante. $\square$

En particular, no existe un error aditivo uniforme acotado con independencia de $n$ para empaquetamientos fijos de tamaño lineal, incluso con grado máximo eliminado dos.

En una familia con suficiente simetría hay una ley exacta. Supongamos que toda permutación de los $d$ vecinos de un vértice $r$ está inducida por un automorfismo de un complejo compatible que fija $r$. Cada diseño empareja los vecinos de $r$ en un emparejamiento perfecto. Este es uniforme, pues los automorfismos actúan transitivamente sobre dichos emparejamientos. Prescribir $m_P$ pares disjuntos de vecinos de $r$ deja $d-2m_P$ vecinos libres. El cociente entre los números de emparejamientos es, pues,
$$
 \Pr(P\subseteq D)
   = \frac{(d-2m_P-1)!!}{(d-1)!!}
   = \prod_{i=0}^{m_P-1}\frac1{d-2i-1},
 \qquad 0\le 2m_P\le d.
$$
Adoptamos la convención $(-1)!!=1$. El argumento requiere transitividad sobre los emparejamientos perfectos de esta única vecindad. Prescribir en varias raíces requeriría conocer la ley conjunta de sus emparejamientos. Para un ejemplo incompleto, eliminemos las tres aristas de un bloque de un complejo completo admisible. Por reetiquetado existe un diseño que contiene ese bloque. El complejo restante es compatible y todos los vecinos restantes de un vértice del bloque eliminado son intercambiables.

El producto también da un error absoluto pequeño en el logaritmo cuando permanece una fracción positiva de los vecinos. Si $2m_P/d\le1-\delta$ con $\delta>0$ fijo, su logaritmo es $-m_P\log d$ menos la suma de $\log(1-x)$ en los puntos medios $x=(2i+1)/d$. Los intervalos tienen longitud $2/d$. En ellos la derivada segunda tiene valor absoluto a lo sumo $\delta^{-2}$, por lo que el error de la regla del punto medio en la suma es a lo sumo $m_P/(6\delta^2d^2)$. Integrando $\log(1-x)$ desde $0$ hasta $2m_P/d$ resulta
$$
 \log\Pr(P\subseteq D)
 =-m_P\log d+m_P+\frac{d-2m_P}{2}\log(1-2m_P/d)
   +O_\delta(m_P/d^2).
$$

La Tabla 2 resume cómo interviene la elección de la prescripción en la probabilidad de completación. En la última fila todos los bloques prescritos tienen la misma raíz.

| Prescripción | Hipótesis | Cantidad determinada |
| --- | --- | --- |
| Empaquetamiento uniforme de $m$ caras | Complejo compatible, $m\le n^2/100$ | Logaritmo de la probabilidad media de completación con error $O(m^2/n^2)$ (Proposición 7.1). |
| Empaquetamiento fijo | Complejos original y residual con holgura fija | Cambio fraccional con error $O_\sigma(n^{-1}\sum_v d_v^2)$. El logaritmo de la probabilidad puede diferir al menos en $\tfrac12\log n-O(1)$ incluso para bloques disjuntos (Proposiciones 8.1 y 8.3). |
| Pares fijos en una estrella | Complejo compatible con vecinos intercambiables en la raíz | Probabilidad exacta por el cociente de números de emparejamientos perfectos. |

Tabla 2. Estimaciones de completación para prescripciones aleatorias y fijas.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) ayudó en el desarrollo en Lean, la revisión de las constantes y la preparación del manuscrito. Lean y mathlib se utilizaron para comprobar los enunciados formales identificados en el suplemento común. El autor es responsable de los argumentos, las citas, el código y la presentación.

## Referencias

[1] M. Delcourt, T. Lesgourgues and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[2] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Paper A, preprint 1.0 (2026). DOI 10.5281/zenodo.24611003.

[3] J. P. Traverso Gianini. *Counting Steiner triple systems and Latin squares with prescribed color statistics*. Author's preprint 1.0 (2026). Reserved DOI 10.5281/zenodo.24308221.

[4] J. P. Traverso Gianini. *Triangle decompositions in dense simplicial complexes: a shared Lean companion*. Supplement to Papers A and B, preprint 1.0 (2026). See the entries on potential bounds, deletion, stopped loads, cover and score recovery.

[5] N. Linial and Z. Luria. *An upper bound on the number of Steiner triple systems*. Random Structures & Algorithms 43 (2013), 399–406. <https://doi.org/10.1002/rsa.20487>

[6] P. Keevash. *Counting designs*. Journal of the European Mathematical Society 20 (2018), 903–927. <https://doi.org/10.4171/JEMS/779>

[7] Y. Tang and Y. Zhao. *Counting near-spanning matchings in Latin squares and Steiner triple systems*. arXiv:2609.11006v2 (2026). <https://arxiv.org/abs/2609.11006v2>

[8] M. Kwan, R. Safavi and Y. Wang. *Counting perfect matchings in Dirac hypergraphs*. Combinatorica 46 (2026), article 5. <https://doi.org/10.1007/s00493-025-00194-8>

[9] J. Kahn. *Asymptotics for Shamir's problem*. Advances in Mathematics 422 (2023), 109019. <https://arxiv.org/abs/1909.06834>

[10] H. Lee. *Matching statistics in regular hypergraphs and applications*. arXiv:2611.17197v1 (2026). <https://arxiv.org/abs/2611.17197v1>
