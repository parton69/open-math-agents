import OddHighExponent.Certificate009

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk80 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 137 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 237 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 279 D) D)) D) (E (J 609 D) D)) (E (J 1869 D) D))) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) (E (J 1163 D) D)) D)) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk80 : (State.search 34295 43440 31 3).Closed :=
  checkCertificate_sound cert_chunk80 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk81 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (P (P D D) (E (J 67 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (P (P D D) D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 117 D) (E (J 123 D) (E (J 123 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 125 D) (E (J 129 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 111 D) (E (J 115 D) D))) (E (J 119 D) (E (J 123 D) D))) D) D) (E (J 153 D) (E (J 161 D) (E (J 161 D) D)))) D) D) (E (J 239 D) (E (J 269 D) (E (J 269 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 127 D) (E (J 131 D) D))) D) D) (E (J 167 D) (E (J 177 D) D))) D) D) (E (J 275 D) (E (J 313 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk81 : (State.search 85 108 43 3).Closed :=
  checkCertificate_sound cert_chunk81 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk82 : Certificate := (P (P (P (S (State.search 85 108 43 3) chunk81) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) (E (J 87 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 127 D) (E (J 131 D) D))) (E (J 137 D) (E (J 143 D) D))) D) D) (E (J 185 D) (E (J 197 D) (E (J 197 D) D)))) D) D) (E (J 327 D) (E (J 383 D) (E (J 385 D) D)))) D) (E (J 897 D) (E (J 1705 D) (E (J 1741 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) (E (J 143 D) D))) (E (J 149 D) (E (J 155 D) D))) D) D) (E (J 207 D) (E (J 223 D) D))) D) D) (E (J 405 D) (E (J 493 D) D))) D) (E (J 1871 D) (E (J 164433 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) D)) (E (J 149 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 407 D) D)) D) (E (J 1921 D) D)) D)))) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) (E (J 97 D) D))) D) D) (E (J 105 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 125 D) (E (J 129 D) D))) (E (J 131 D) (E (J 135 D) D))) D) (E (J 149 D) (E (J 153 D) D))) D) D) (E (J 189 D) (E (J 199 D) D))) (E (J 211 D) (E (J 225 D) (E (J 225 D) D)))) D) D) (E (J 351 D) (E (J 401 D) (E (J 401 D) D)))) D) D) (E (J 2081 D) (E (J 26821 D) (E (J 35897 D) D))))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 145 D) D)) D) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 219 D) (E (J 233 D) D))) (E (J 249 D) (E (J 267 D) D))) D) D) (E (J 469 D) (E (J 561 D) D))) D) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) (E (J 219 D) D)) (E (J 249 D) D)) D) D) (E (J 473 D) D)) D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk82 : (State.search 85 108 37 3).Closed :=
  checkCertificate_sound cert_chunk82 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk83 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) (E (J 131 D) D))) D) (E (J 137 D) (E (J 137 D) D))) (E (J 139 D) (E (J 141 D) D))) D) (E (J 147 D) (E (J 149 D) D))) (E (J 151 D) (E (J 153 D) D))) D) (E (J 161 D) (E (J 163 D) D))) D) D) D) (E (J 189 D) (E (J 193 D) D))) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 257 D) (E (J 269 D) D))) D) D) (E (J 351 D) (E (J 375 D) D))) (E (J 405 D) (E (J 439 D) D))) D) (E (J 609 D) (E (J 705 D) D))) D) D) (E (J 5183 D) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 233 D) D)) D) D) (E (J 287 D) D)) D) (E (J 349 D) D)) D) D) (E (J 543 D) (E (J 603 D) D))) (E (J 685 D) (E (J 791 D) D))) D) (E (J 1585 D) (E (J 2431 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 291 D) D)) D) (E (J 353 D) D)) D) D) (E (J 553 D) D)) (E (J 701 D) D)) D) (E (J 1671 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk83 : (State.power 85 108 31 1 2).Closed :=
  checkCertificate_sound cert_chunk83 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk84 : Certificate := (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 141 D) D))) (E (J 141 D) (E (J 143 D) D))) D) D) (E (J 149 D) (E (J 151 D) D))) D) (E (J 155 D) (E (J 155 D) D))) D) D) D) D) D) D) (E (J 181 D) (E (J 185 D) D))) D) (E (J 193 D) (E (J 197 D) D))) (E (J 199 D) (E (J 203 D) D))) D) (E (J 215 D) (E (J 219 D) D))) (E (J 225 D) (E (J 229 D) D))) D) (E (J 247 D) (E (J 253 D) D))) D) D) D) (E (J 319 D) (E (J 333 D) D))) D) D) (E (J 429 D) (E (J 459 D) D))) D) (E (J 581 D) (E (J 639 D) D))) D) D) (E (J 1439 D) (E (J 1961 D) D))) (E (J 3181 D) (E (J 8423 D) D)))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 505 D) D)) D) D) (E (J 851 D) D)) D) (E (J 1745 D) D)) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 289 D) D)) (E (J 307 D) D)) D) (E (J 349 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 879 D) D)) D) (E (J 1875 D) D)) D)) (E (J 75 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk84 : (State.power 85 108 29 1 2).Closed :=
  checkCertificate_sound cert_chunk84 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk85 : Certificate := (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 355 D) D)) D) (E (J 359 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 373 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) D) D) (E (J 401 D) D)) D) (E (J 407 D) D)) (E (J 411 D) D)) D) (E (J 417 D) D)) D) D) D) D) D) D) (E (J 447 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 477 D) D)) D) (E (J 489 D) D)) D) D) (E (J 509 D) D)) (E (J 517 D) D)) D) D) (E (J 541 D) D)) D) D) (E (J 569 D) D)) D) D) (E (J 599 D) D)) D) D) D) D) (E (J 665 D) D)) (E (J 681 D) D)) D) D) (E (J 735 D) D)) D) (E (J 777 D) D)) (E (J 801 D) D)) D) (E (J 855 D) D)) D) D) D) D) D) (E (J 1093 D) D)) D) D) D) D) D) (E (J 1587 D) D)) (E (J 1727 D) D)) D) (E (J 2107 D) D)) (E (J 2377 D) D)) D) D) D) D) (E (J 7527 D) (E (J 9757 D) D))) (E (J 13997 D) (E (J 24747 D) D))) D)) (E (J 259 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 815 D) D)) D) (E (J 835 D) D)) D) D) (E (J 865 D) D)) D) D) (E (J 899 D) D)) D) D) D) (E (J 951 D) D)) D) D) (E (J 995 D) D)) D) (E (J 1029 D) D)) (E (J 1047 D) D)) D) D) D) D) (E (J 1149 D) D)) D) D) (E (J 1225 D) D)) D) D) D) D) D) D) (E (J 1463 D) D)) D) (E (J 1555 D) D)) (E (J 1607 D) D)) D) (E (J 1723 D) D)) D) D) D) D) D) D) (E (J 2351 D) D)) D) D) D) D) (E (J 3277 D) D)) (E (J 3569 D) D)) D) (E (J 4367 D) D)) D) D) (E (J 6697 D) D)) (E (J 8199 D) D)) D) D) (E (J 26691 D) D)) D)) (E (J 265 D) (E (J 265 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk85 : (State.power 85 108 23 1 2).Closed :=
  checkCertificate_sound cert_chunk85 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk86 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 75 D) (E (J 75 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) (E (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) (E (J 79 D) D))) (E (J 81 D) (E (J 83 D) D))) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) (E (J 105 D) (E (J 109 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) (E (J 99 D) D))) (E (J 101 D) (E (J 103 D) D))) D) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 131 D) (E (J 135 D) D))) (E (J 141 D) (E (J 147 D) D))) D) D) (E (J 193 D) (E (J 205 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 209 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk86 : (State.search 1445 1842 47 3).Closed :=
  checkCertificate_sound cert_chunk86 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk87 : Certificate := (P (P (P (S (State.search 1445 1842 47 3) chunk86) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 125 D) (E (J 129 D) D))) D) (E (J 139 D) (E (J 145 D) D))) D) D) (E (J 175 D) (E (J 183 D) D))) (E (J 193 D) (E (J 205 D) D))) D) D) (E (J 307 D) (E (J 343 D) D))) D) D) (E (J 1115 D) (E (J 2205 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 133 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 2715 D) D))) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) (E (J 123 D) D))) D) D) (E (J 137 D) (E (J 141 D) D))) (E (J 145 D) (E (J 149 D) D))) D) (E (J 165 D) (E (J 171 D) D))) D) D) (E (J 217 D) (E (J 231 D) D))) (E (J 247 D) (E (J 265 D) D))) D) D) (E (J 465 D) (E (J 555 D) D))) D) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 159 D) D)) D) (E (J 183 D) D)) D) D) (E (J 249 D) D)) (E (J 289 D) D)) D) D) (E (J 637 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk87 : (State.search 1445 1842 41 3).Closed :=
  checkCertificate_sound cert_chunk87 _ (by decide +kernel)

end OddHighExponent
