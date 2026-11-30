import OddHighExponent.Certificate008

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk72 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 43 D) (E (J 45 D) (E (J 45 D) D)))) D) (E (P (P D (E (J 45 D) (E (J 45 D) D))) D) (E (P (P D (E (J 45 D) D)) D) D)))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D (E (J 45 D) D))) (E (J 45 D) (E (J 47 D) D))) D) (E (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) D))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 45 D) D)) D) D)) D) D) D)))) (S (State.power 5 6 29 1 3) chunk68)) D) D) (E (P (P (P (S (State.search 115 144 31 3) chunk69) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) (E (J 71 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) (E (J 85 D) D)))) D) D) (E (J 97 D) (E (J 101 D) (E (J 101 D) D)))) D) D) (E (J 127 D) (E (J 135 D) (E (J 135 D) D)))) D) (E (J 169 D) (E (J 185 D) (E (J 185 D) D)))) (E (J 207 D) (E (J 237 D) (E (J 237 D) D)))) D) (E (J 447 D) (E (J 657 D) (E (J 665 D) D)))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) (E (J 79 D) D))) D) D) (E (J 87 D) (E (J 89 D) D))) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 109 D) (E (J 115 D) D))) D) D) (E (J 149 D) (E (J 159 D) D))) D) (E (J 209 D) (E (J 235 D) D))) (E (J 273 D) (E (J 325 D) D))) D) (E (J 923 D) (E (J 2693 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 149 D) D)) D) (E (J 211 D) D)) (E (J 277 D) D)) D) (E (J 959 D) D))) D)))) D) D) (S (State.power 5 6 23 2 3) chunk71)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk72 : (State.search 5 6 23 4).Closed :=
  checkCertificate_sound cert_chunk72 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk73 : Certificate := (P (P (P (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) D) (E (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) D) D) (E (J 99 D) (E (J 103 D) (E (J 103 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 73 D) D))) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 89 D) (E (J 91 D) (E (J 91 D) D)))) D) D) (E (J 111 D) (E (J 117 D) (E (J 117 D) D)))) D) (E (J 143 D) (E (J 155 D) (E (J 155 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 119 D) (E (J 127 D) D))) D) (E (J 155 D) (E (J 169 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 157 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk73 : (State.search 95 120 41 3).Closed :=
  checkCertificate_sound cert_chunk73 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk74 : Certificate := (P (P (P (P (P (S (State.search 95 120 41 3) chunk73) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) (E (J 119 D) D)))) D) D) (E (J 157 D) (E (J 169 D) (E (J 169 D) D)))) D) (E (J 227 D) (E (J 257 D) (E (J 257 D) D)))) (E (J 303 D) (E (J 367 D) (E (J 369 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 125 D) (E (J 131 D) D))) D) D) (E (J 177 D) (E (J 193 D) D))) D) (E (J 269 D) (E (J 315 D) D))) (E (J 385 D) (E (J 497 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) (E (J 271 D) D)) (E (J 389 D) D)) D) D)))) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 91 D) D))) D) D) (E (J 97 D) (E (J 97 D) D))) D) (E (J 103 D) (E (J 103 D) D))) D) D) (E (J 115 D) (E (J 117 D) D))) (E (J 119 D) (E (J 123 D) D))) D) (E (J 133 D) (E (J 137 D) D))) D) D) (E (J 165 D) (E (J 173 D) D))) (E (J 181 D) (E (J 191 D) (E (J 191 D) D)))) D) D) (E (J 275 D) (E (J 305 D) (E (J 305 D) D)))) D) D) (E (J 789 D) (E (J 1217 D) (E (J 1231 D) D)))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) (E (J 139 D) D))) D) (E (J 153 D) (E (J 159 D) D))) D) D) (E (J 197 D) (E (J 209 D) D))) (E (J 221 D) (E (J 237 D) D))) D) D) (E (J 381 D) (E (J 441 D) D))) D) D) (E (J 3883 D) D))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 4443 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk74 : (State.search 95 120 31 3).Closed :=
  checkCertificate_sound cert_chunk74 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk75 : Certificate := (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) (E (J 101 D) D))) D) D) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 121 D) (E (J 123 D) D))) D) (E (J 131 D) (E (J 135 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 161 D) (E (J 167 D) D))) D) (E (J 187 D) (E (J 195 D) D))) D) D) (E (J 255 D) (E (J 275 D) (E (J 275 D) D)))) (E (J 297 D) (E (J 325 D) (E (J 325 D) D)))) D) D) (E (J 679 D) (E (J 889 D) (E (J 895 D) D)))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) (E (J 191 D) D))) (E (J 199 D) (E (J 207 D) D))) D) (E (J 237 D) (E (J 251 D) D))) D) D) (E (J 363 D) (E (J 401 D) D))) (E (J 453 D) (E (J 519 D) D))) D) D) (E (J 3079 D) D))) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 143 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) D)) (E (J 199 D) D)) D) (E (J 239 D) D)) D) D) (E (J 367 D) D)) (E (J 461 D) D)) D) D) (E (J 3505 D) D))) (E (J 51 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk75 : (State.power 95 120 29 1 2).Closed :=
  checkCertificate_sound cert_chunk75 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk76 : Certificate := (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 175 D) D))) D) D) (E (J 181 D) (E (J 181 D) D))) D) (E (J 185 D) (E (J 187 D) D))) D) D) (E (J 193 D) (E (J 195 D) D))) D) D) (E (J 203 D) (E (J 205 D) D))) (E (J 207 D) (E (J 209 D) D))) D) D) D) D) (E (J 229 D) (E (J 233 D) D))) (E (J 235 D) (E (J 239 D) D))) D) D) (E (J 255 D) (E (J 259 D) D))) D) (E (J 273 D) (E (J 277 D) D))) D) D) D) D) D) D) (E (J 371 D) (E (J 381 D) D))) D) (E (J 421 D) (E (J 435 D) D))) (E (J 453 D) (E (J 471 D) D))) D) (E (J 541 D) (E (J 571 D) D))) (E (J 603 D) (E (J 641 D) D))) D) (E (J 799 D) (E (J 873 D) D))) D) D) D) (E (J 2991 D) (E (J 4773 D) D))) D)) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 213 D) D)) (E (J 215 D) D)) D) (E (J 221 D) D)) (E (J 223 D) D)) D) D) D) D) (E (J 239 D) D)) (E (J 241 D) D)) D) D) (E (J 253 D) D)) D) D) (E (J 267 D) D)) D) (E (J 279 D) D)) D) D) (E (J 299 D) D)) D) D) (E (J 323 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 395 D) D)) (E (J 411 D) D)) D) D) (E (J 477 D) D)) D) (E (J 539 D) D)) D) D) D) D) D) D) (E (J 1127 D) D)) D) (E (J 1769 D) D)) (E (J 2529 D) D)) D) (E (J 27977 D) D))) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 563 D) D)) D) D) D) D) D) D) (E (J 1237 D) D)) D) (E (J 2055 D) D)) (E (J 3157 D) D)) D)) (E (J 103 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk76 : (State.power 95 120 23 1 2).Closed :=
  checkCertificate_sound cert_chunk76 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk77 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 63 D) (E (J 63 D) D))) D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) (E (J 71 D) D))) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (J 135 D) (E (J 143 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 145 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 159 D) (E (J 171 D) D))) D) (E (J 229 D) (E (J 261 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 265 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk77 : (State.search 1805 2286 41 3).Closed :=
  checkCertificate_sound cert_chunk77 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk78 : Certificate := (P (P (P (P (P (S (State.search 1805 2286 41 3) chunk77) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 93 D) D))) D) (E (J 99 D) (E (J 103 D) D))) D) D) (E (J 117 D) (E (J 121 D) D))) (E (J 125 D) (E (J 129 D) D))) D) D) (E (J 165 D) (E (J 175 D) D))) D) D) (E (J 269 D) (E (J 305 D) D))) D) (E (J 561 D) (E (J 797 D) D))) (E (J 1485 D) (E (J 10781 D) D)))) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 333 D) D)) D) (E (J 933 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) (E (J 143 D) D))) D) D) (E (J 163 D) (E (J 169 D) D))) (E (J 175 D) (E (J 181 D) D))) D) (E (J 205 D) (E (J 215 D) D))) D) D) (E (J 291 D) (E (J 315 D) D))) (E (J 347 D) (E (J 383 D) D))) D) D) (E (J 1001 D) (E (J 1541 D) D))) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 163 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 413 D) D)) (E (J 533 D) D)) D) D)) (E (J 53 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk78 : (State.search 1805 2286 31 3).Closed :=
  checkCertificate_sound cert_chunk78 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk79 : Certificate := (P (P (P (P (S (State.search 1805 2286 31 3) chunk78) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) (E (J 207 D) D))) D) D) (E (J 253 D) (E (J 267 D) D))) (E (J 281 D) (E (J 297 D) D))) D) (E (J 367 D) (E (J 399 D) D))) D) D) (E (J 783 D) (E (J 987 D) D))) (E (J 1369 D) (E (J 2231 D) D))) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 227 D) D)) D) (E (J 261 D) D)) D) D) (E (J 359 D) D)) (E (J 415 D) D)) D) (E (J 635 D) D)) D) D) (E (J 7795 D) D))) (E (J 59 D) D)))) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 227 D) D)) D) D) D) D) D) (E (J 241 D) D)) D) D) D) D) D) (E (J 259 D) D)) (E (J 261 D) D)) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 343 D) D)) D) (E (J 361 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 439 D) D)) (E (J 457 D) D)) D) D) D) D) (E (J 583 D) D)) (E (J 621 D) D)) D) D) (E (J 783 D) D)) D) (E (J 965 D) D)) D) D) D) D) D) D) (E (J 14523 D) D))) (E (J 139 D) (E (J 141 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk79 : (State.search 1805 2286 23 3).Closed :=
  checkCertificate_sound cert_chunk79 _ (by decide +kernel)

end OddHighExponent
