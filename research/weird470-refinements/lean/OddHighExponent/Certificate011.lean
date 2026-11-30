import OddHighExponent.Certificate010

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk88 : Certificate := (P (P (P (P (P (S (State.search 1445 1842 41 3) chunk87) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 175 D) (E (J 181 D) D))) D) D) (E (J 213 D) (E (J 223 D) D))) (E (J 233 D) (E (J 245 D) D))) D) (E (J 289 D) (E (J 309 D) D))) D) D) (E (J 497 D) (E (J 573 D) D))) (E (J 683 D) (E (J 845 D) D))) D) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) D)) D) D) (E (J 253 D) D)) (E (J 279 D) D)) D) (E (J 363 D) D)) D) D) (E (J 769 D) D)) (E (J 1327 D) D)) D)) D))) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 341 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 823 D) (E (J 933 D) D))) D) (E (J 1633 D) (E (J 2203 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 297 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 397 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 989 D) D)) D) D) (E (J 4831 D) D))) (E (J 81 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk88 : (State.search 1445 1842 31 3).Closed :=
  checkCertificate_sound cert_chunk88 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk89 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 145 D) D)) D) D) (E (J 199 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 1419 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) (E (J 511 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk89 : (State.search 24565 31320 41 3).Closed :=
  checkCertificate_sound cert_chunk89 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk90 : Certificate := (P (P (P (P (P (P (S (State.search 24565 31320 41 3) chunk89) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 223 D) D)) (E (J 243 D) D)) D) (E (J 305 D) D)) D) D) (E (J 549 D) D)) (E (J 785 D) D)) D) D)) (E (J 57 D) D))) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 171 D) D)) (E (J 175 D) D)) D) D) (E (J 185 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 239 D) D)) D) (E (J 259 D) D)) (E (J 271 D) D)) D) (E (J 299 D) D)) (E (J 317 D) D)) D) (E (J 365 D) D)) D) D) D) (E (J 547 D) D)) D) D) (E (J 977 D) D)) D) (E (J 2379 D) D)) D)) (E (J 81 D) D))) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 333 D) D)) D) D) D) D) D) D) (E (J 491 D) D)) D) (E (J 583 D) D)) (E (J 647 D) D)) D) (E (J 843 D) D)) (E (J 1005 D) D)) D) (E (J 1695 D) D)) D) D)) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk90 : (State.search 24565 31320 29 3).Closed :=
  checkCertificate_sound cert_chunk90 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk91 : Certificate := (E (J 21 (P (P (P (P (S (State.search 1445 1842 31 3) chunk88) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) (E (J 525 D) D)) (E (J 575 D) D)) D) (E (J 727 D) D)) (E (J 843 D) D)) D) (E (J 1279 D) D)) D) D) D)) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 489 D) D)) D) D) D) D) D) D) (E (J 927 D) D)) D) (E (J 1321 D) D)) (E (J 1703 D) D)) D) (E (J 4401 D) D)) (E (J 27139 D) D))) (E (J 101 D) D)))) D) D) (E (J 419 (P (P (P D D) D) (E (J 135795 D) D))) (E (J 1753 D) (E (J 2035 D) D))))) (E (J 21 (P (P (P (S (State.search 24565 31320 29 3) chunk90) D) D) (E (J 455 D) (E (J 2641 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 45 (P (P (P D D) D) (E (J 1441 D) D))) D)) (E (J 47 (P (P D D) D)) D)) D) (E (J 53 D) D)) D) D) (E (J 75 D) D)) (E (J 91 D) D)) D) D) (E (J 457 D) D))) (E (J 21 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk91 : (State.power 5 6 17 2 3).Closed :=
  checkCertificate_sound cert_chunk91 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk92 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 101 D) (E (J 103 D) D))) D) D) D) (E (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D (E (J 105 D) D))) (E (J 105 D) (E (J 107 D) D))) D) (E (J 111 D) (E (J 111 D) D))) D) D) D) (E (J 123 D) (E (J 125 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 119 D) (E (J 119 D) D))) D) D) D) (E (J 133 D) (E (J 135 D) D))) D) D) (E (J 149 D) (E (J 153 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) (E (J 119 D) D))) (E (J 119 D) (E (J 121 D) D))) D) (E (J 125 D) (E (J 127 D) D))) (E (J 127 D) (E (J 129 D) D))) D) (E (J 135 D) (E (J 137 D) D))) D) D) D) (E (J 153 D) (E (J 157 D) D))) D) D) (E (J 175 D) (E (J 181 D) D))) D) (E (J 197 D) (E (J 203 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 205 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk92 : (State.search 65 84 73 3).Closed :=
  checkCertificate_sound cert_chunk92 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk93 : Certificate := (P (P (P (S (State.search 65 84 73 3) chunk92) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) (E (J 119 D) D))) D) (E (J 123 D) (E (J 123 D) D))) (E (J 125 D) (E (J 127 D) D))) D) (E (J 131 D) (E (J 133 D) D))) (E (J 135 D) (E (J 137 D) D))) D) (E (J 143 D) (E (J 145 D) D))) D) D) D) (E (J 163 D) (E (J 167 D) D))) D) D) (E (J 189 D) (E (J 193 D) D))) D) (E (J 213 D) (E (J 221 D) D))) D) D) (E (J 273 D) (E (J 287 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) (E (J 131 D) D))) D) (E (J 137 D) (E (J 137 D) D))) (E (J 139 D) (E (J 141 D) D))) D) (E (J 147 D) (E (J 149 D) D))) (E (J 151 D) (E (J 153 D) D))) D) (E (J 161 D) (E (J 165 D) D))) D) D) D) (E (J 189 D) (E (J 195 D) D))) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 259 D) (E (J 269 D) D))) D) D) (E (J 353 D) (E (J 377 D) D))) (E (J 407 D) (E (J 443 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 447 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk93 : (State.search 65 84 67 3).Closed :=
  checkCertificate_sound cert_chunk93 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk94 : Certificate := (P (P (P (P (S (State.search 65 84 67 3) chunk93) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) (E (J 135 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) D) D) D) D) (E (J 161 D) (E (J 163 D) D))) D) (E (J 171 D) (E (J 173 D) D))) (E (J 175 D) (E (J 177 D) D))) D) (E (J 187 D) (E (J 191 D) D))) (E (J 195 D) (E (J 197 D) D))) D) (E (J 211 D) (E (J 215 D) D))) D) D) D) (E (J 261 D) (E (J 271 D) D))) D) D) (E (J 331 D) (E (J 347 D) D))) D) (E (J 413 D) (E (J 443 D) D))) D) D) (E (J 721 D) (E (J 831 D) D))) (E (J 993 D) (E (J 1233 D) D))) D) (E (J 5651 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 183 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) D) D) D) (E (J 281 D) D)) D) D) (E (J 363 D) D)) D) (E (J 465 D) D)) D) D) (E (J 891 D) D)) (E (J 1349 D) D)) D)) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) (E (J 139 D) D))) D) D) (E (J 145 D) (E (J 147 D) D))) D) (E (J 151 D) (E (J 153 D) D))) D) D) D) D) D) D) (E (J 177 D) (E (J 179 D) D))) D) (E (J 187 D) (E (J 191 D) D))) (E (J 193 D) (E (J 197 D) D))) D) (E (J 209 D) (E (J 213 D) D))) (E (J 217 D) (E (J 221 D) D))) D) (E (J 239 D) (E (J 245 D) D))) D) D) D) (E (J 305 D) (E (J 317 D) D))) D) D) (E (J 405 D) (E (J 429 D) D))) D) (E (J 535 D) (E (J 585 D) D))) D) D) (E (J 1191 D) (E (J 1527 D) D))) (E (J 2177 D) (E (J 3793 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) (E (J 333 D) D)) D) D) (E (J 457 D) D)) D) (E (J 631 D) D)) D) D) (E (J 1793 D) D)) (E (J 5657 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk94 : (State.search 65 84 59 3).Closed :=
  checkCertificate_sound cert_chunk94 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk95 : Certificate := (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) (E (J 161 D) D))) D) D) (E (J 167 D) (E (J 169 D) D))) (E (J 169 D) (E (J 171 D) D))) D) D) D) D) (E (J 185 D) (E (J 187 D) D))) (E (J 189 D) (E (J 191 D) D))) D) D) (E (J 201 D) (E (J 203 D) D))) D) (E (J 211 D) (E (J 215 D) D))) D) D) D) D) D) D) (E (J 267 D) (E (J 271 D) D))) D) (E (J 291 D) (E (J 299 D) D))) (E (J 307 D) (E (J 315 D) D))) D) (E (J 345 D) (E (J 355 D) D))) (E (J 369 D) (E (J 383 D) D))) D) (E (J 433 D) (E (J 455 D) D))) D) D) D) (E (J 721 D) (E (J 791 D) D))) D) D) (E (J 1711 D) (E (J 2269 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 171 D) D)) D) D) (E (J 177 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 197 D) D)) (E (J 201 D) D)) D) D) (E (J 217 D) D)) D) (E (J 229 D) D)) D) D) D) D) D) D) (E (J 293 D) D)) D) (E (J 325 D) D)) (E (J 343 D) D)) D) (E (J 391 D) D)) (E (J 423 D) D)) D) (E (J 511 D) D)) D) D) D) (E (J 963 D) D)) D) D) (E (J 4257 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk95 : (State.power 65 84 53 1 2).Closed :=
  checkCertificate_sound cert_chunk95 _ (by decide +kernel)

end OddHighExponent
