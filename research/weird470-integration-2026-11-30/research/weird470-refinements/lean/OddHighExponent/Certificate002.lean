import OddHighExponent.Certificate001

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk16 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 117 D) D)) (E (J 133 D) D)) D) (E (J 205 D) D)) D) D)) (E (J 33 D) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 567 D) D)) D)) (E (J 49 D) D))) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) (E (J 299 D) D)) (E (J 337 D) D)) D) (E (J 467 D) D)) D) D) (E (J 1445 D) D)) (E (J 6889 D) D))) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 117 D) D)) D)) D) D) (E (J 31 (P D D)) D)) D) (E (J 43 D) D)) (E (J 57 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : (State.power 7 8 13 4 3).Closed :=
  checkCertificate_sound cert_chunk16 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk17 : Certificate := (P (P (P (P (P (P (P D (E D (E (P D D) (E (P D D) D)))) (E (P (P D D) (E (J 49 D) (E (J 51 D) (E (J 51 D) D)))) (E (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (P (P D D) (E (J 51 D) D)) D)))) D) (E (P (P (P (P (P D (E (J 51 D) (E (J 53 D) (E (J 53 D) D)))) D) (E (J 57 D) (E (J 59 D) (E (J 59 D) D)))) (E (J 61 D) (E (J 63 D) (E (J 63 D) D)))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) (E (J 61 D) D)))) D) D) (E (J 69 D) (E (J 71 D) (E (J 71 D) D)))) D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D)))) (E (J 89 D) (E (J 93 D) (E (J 93 D) D)))) D) (E (J 115 D) (E (J 125 D) (E (J 125 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) (E (J 87 D) (E (J 91 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (J 129 D) (E (J 143 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : (State.search 77 96 31 3).Closed :=
  checkCertificate_sound cert_chunk17 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk18 : Certificate := (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 93 D) (E (J 95 D) D))) D) (E (J 101 D) (E (J 105 D) (E (J 105 D) D)))) D) D) (E (J 119 D) (E (J 123 D) (E (J 123 D) D)))) (E (J 129 D) (E (J 133 D) (E (J 133 D) D)))) D) D) (E (J 169 D) (E (J 181 D) (E (J 181 D) D)))) D) D) (E (J 283 D) (E (J 323 D) (E (J 325 D) D)))) D) (E (J 629 D) (E (J 941 D) (E (J 953 D) D)))) (E (J 2073 D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 125 D) (E (J 129 D) D))) D) D) (E (J 153 D) (E (J 159 D) D))) (E (J 167 D) (E (J 175 D) D))) D) D) (E (J 245 D) (E (J 267 D) D))) D) D) (E (J 583 D) (E (J 785 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 611 D) D)) D)) (E (J 43 (P (P D (E (J 611 D) D)) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : (State.power 77 96 23 1 2).Closed :=
  checkCertificate_sound cert_chunk18 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk19 : Certificate := (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) (E (J 143 D) D))) D) (E (J 149 D) (E (J 151 D) D))) (E (J 153 D) (E (J 155 D) D))) D) (E (J 161 D) (E (J 163 D) D))) (E (J 167 D) (E (J 169 D) D))) D) (E (J 179 D) (E (J 181 D) D))) D) D) D) (E (J 213 D) (E (J 219 D) D))) D) D) (E (J 257 D) (E (J 267 D) D))) D) (E (J 305 D) (E (J 321 D) D))) D) D) (E (J 445 D) (E (J 487 D) D))) (E (J 537 D) (E (J 601 D) D))) D) (E (J 969 D) (E (J 1231 D) (E (J 1237 D) D)))) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 337 D) (E (J 349 D) D))) D) D) D) (E (J 489 D) (E (J 521 D) D))) D) D) (E (J 805 D) (E (J 911 D) D))) D) (E (J 1565 D) (E (J 2079 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 169 D) D)) (E (J 171 D) D)) D) D) (E (J 183 D) D)) D) (E (J 191 D) D)) D) D) D) D) D) D) (E (J 233 D) D)) D) (E (J 253 D) D)) (E (J 265 D) D)) D) (E (J 293 D) D)) (E (J 309 D) D)) D) (E (J 353 D) D)) D) D) D) (E (J 525 D) D)) D) D) (E (J 905 D) D)) D) (E (J 1995 D) D)) D)) (E (J 75 D) (E (J 75 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : (State.power 77 96 19 1 2).Closed :=
  checkCertificate_sound cert_chunk19 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk20 : Certificate := (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 301 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 315 D) D)) D) (E (J 321 D) D)) D) D) (E (J 329 D) D)) (E (J 331 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 353 D) D)) D) D) (E (J 365 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 393 D) D)) D) D) (E (J 411 D) D)) D) (E (J 423 D) D)) (E (J 431 D) D)) D) (E (J 445 D) D)) D) D) D) D) D) (E (J 501 D) D)) D) D) D) D) D) (E (J 585 D) D)) (E (J 603 D) D)) D) (E (J 645 D) D)) (E (J 667 D) D)) D) D) D) D) (E (J 827 D) D)) (E (J 871 D) D)) D) D) (E (J 1047 D) D)) D) D) (E (J 1337 D) D)) D) (E (J 1661 D) D)) D) D) (E (J 2709 D) D)) D) D) (E (J 8505 D) D)) (E (J 34179 D) D))) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 983 D) D)) (E (J 1045 D) D)) D) D) (E (J 1311 D) D)) D) D) (E (J 1797 D) D)) D) (E (J 2435 D) D)) D) D) (E (J 5635 D) D)) D) D)) (E (J 151 D) (E (J 151 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : (State.power 77 96 17 2 2).Closed :=
  checkCertificate_sound cert_chunk20 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk21 : Certificate := (P (P (P (P (P (P (P (S (State.search 77 96 31 3) chunk17) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 61 D) (E (J 61 D) D)))) D) D) (E (J 69 D) (E (J 69 D) (E (J 69 D) D)))) D) D) (E (J 81 D) (E (J 85 D) (E (J 85 D) D)))) D) (E (J 97 D) (E (J 103 D) (E (J 103 D) D)))) (E (J 109 D) (E (J 117 D) (E (J 117 D) D)))) D) (E (J 151 D) (E (J 171 D) (E (J 171 D) D)))) D) D) (E (J 671 D) (E (J 2077 D) (E (J 2227 D) (E (J 2231 D) D))))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 63 D) D))) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 109 D) (E (J 117 D) D))) (E (J 125 D) (E (J 135 D) D))) D) (E (J 183 D) (E (J 211 D) D))) D) D) (E (J 2939 D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3325 D) D)) (E (P (P D D) (E (J 3341 D) D)) D))))) D) D) (S (State.power 77 96 23 1 2) chunk18)) D) (S (State.power 77 96 19 1 2) chunk19)) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) (E (J 201 D) D))) (E (J 203 D) (E (J 203 D) D))) D) (E (J 207 D) (E (J 209 D) D))) (E (J 209 D) (E (J 211 D) D))) D) D) D) D) (E (J 223 D) (E (J 225 D) D))) (E (J 227 D) (E (J 227 D) D))) D) D) (E (J 237 D) (E (J 239 D) D))) D) D) (E (J 249 D) (E (J 251 D) D))) D) (E (J 259 D) (E (J 261 D) D))) D) D) (E (J 275 D) (E (J 277 D) D))) D) D) (E (J 295 D) (E (J 299 D) D))) (E (J 303 D) (E (J 307 D) D))) D) D) D) D) (E (J 355 D) (E (J 361 D) D))) (E (J 369 D) (E (J 377 D) D))) D) D) (E (J 421 D) (E (J 431 D) D))) D) (E (J 467 D) (E (J 481 D) D))) D) D) D) D) D) D) (E (J 855 D) (E (J 915 D) D))) D) (E (J 1179 D) (E (J 1307 D) D))) (E (J 1473 D) (E (J 1689 D) D))) D) (E (J 3135 D) (E (J 4431 D) D))) (E (J 7775 D) (E (J 31715 D) D)))) (S (State.power 77 96 17 2 2) chunk20)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : (State.search 77 96 17 3).Closed :=
  checkCertificate_sound cert_chunk21 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk22 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P D (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) (E (J 101 D) (E (J 105 D) D))) (E (J 113 D) (E (J 121 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 73 D) D))) D) (E (J 77 D) (E (J 77 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 147 D) (E (J 157 D) D))) D) (E (J 205 D) (E (J 231 D) D))) (E (J 267 D) (E (J 315 D) D))) D) (E (J 851 D) (E (J 2153 D) (E (J 2247 D) D))))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 259 D) D)) (E (J 365 D) (E (J 463 D) D))) D) (E (J 5967 D) D))) (E (J 35 (P (P (P (P (P D D) (E (J 261 D) D)) (E (J 369 D) D)) D) (E (J 7401 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : (State.search 847 1064 31 3).Closed :=
  checkCertificate_sound cert_chunk22 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk23 : Certificate := (P (P (P (P (S (State.search 847 1064 31 3) chunk22) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) (E (J 113 D) (E (J 115 D) D))) D) D) (E (J 143 D) (E (J 149 D) D))) D) D) (E (J 215 D) (E (J 237 D) D))) D) (E (J 369 D) (E (J 459 D) D))) (E (J 627 D) (E (J 987 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 287 D) D)) D) (E (J 643 D) D)) (E (J 2251 D) D))) (E (J 39 (P (P (P (P D (E (J 289 D) D)) D) (E (J 661 D) D)) (E (J 2471 D) D))) D)))) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) (E (J 137 D) D))) (E (J 139 D) (E (J 141 D) D))) D) (E (J 147 D) (E (J 149 D) D))) D) D) D) (E (J 171 D) (E (J 173 D) D))) D) D) (E (J 197 D) (E (J 203 D) D))) D) (E (J 225 D) (E (J 233 D) D))) D) D) (E (J 291 D) (E (J 307 D) D))) (E (J 327 D) (E (J 351 D) D))) D) (E (J 451 D) (E (J 501 D) D))) D) D) (E (J 1295 D) (E (J 1969 D) D))) (E (J 4437 D) D))) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 809 D) D)) D) (E (J 2453 D) D))) (E (J 65 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : (State.search 847 1064 23 3).Closed :=
  checkCertificate_sound cert_chunk23 _ (by decide +kernel)

end OddHighExponent
