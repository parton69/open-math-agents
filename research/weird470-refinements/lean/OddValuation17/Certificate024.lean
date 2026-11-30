import OddValuation17.Certificate023

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk192 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 44965 59724 401 2) chunk191) D) (E (J 759 D) D)) D) D) D) (E (J 789 D) D)) D) D) (E (J 815 D) D)) D) (E (J 835 D) D)) D) D) (E (J 865 D) D)) D) D) (E (J 899 D) D)) D) D) D) (E (J 951 D) D)) D) D) (E (J 995 D) D)) D) (E (J 1029 D) D)) (E (J 1047 D) D)) D) D) D) D) (E (J 1149 D) D)) D) D) (E (J 1225 D) D)) D) D) D) D) D) D) (E (J 1463 D) D)) D) (E (J 1555 D) D)) (E (J 1607 D) D)) D) (E (J 1723 D) D)) D) D) D) D) D) D) (E (J 2351 D) D)) D) D) D) D) (E (J 3277 D) D)) (E (J 3569 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk192 : (State.search 44965 59724 279 2).Closed :=
  checkCertificate_sound cert_chunk192 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk193 : Certificate := (J 19 (P (P (P (P (S (State.search 85 108 29 3) chunk189) D) D) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1955 2592 239 2) chunk190) D) D) (E (J 735 D) (E (J 745 D) D))) D) (E (J 777 D) (E (J 789 D) D))) (E (J 801 D) (E (J 815 D) D))) D) (E (J 855 D) (E (J 871 D) D))) D) D) D) D) D) (E (J 1093 D) (E (J 1121 D) D))) D) D) D) D) D) (E (J 1587 D) (E (J 1653 D) D))) (E (J 1727 D) (E (J 1807 D) D))) D) (E (J 2107 D) (E (J 2233 D) D))) (E (J 2377 D) (E (J 2543 D) D))) D) D) D) D) (E (J 7527 D) (E (J 9757 D) D))) (E (J 13995 D) (E (J 24743 D) D))) D)) (E (J 259 (P (P (P (P (P (P (P (P (P (S (State.search 44965 59724 279 2) chunk192) (E (J 4367 D) D)) D) D) (E (J 6697 D) D)) (E (J 8199 D) D)) D) D) (E (J 26689 D) D)) D)) (E (J 265 D) (E (J 265 D) D))))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk193 : (State.search 85 108 19 3).Closed :=
  checkCertificate_sound cert_chunk193 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk194 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 75 D) (E (J 75 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) (E (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) (E (J 79 D) D))) (E (J 81 D) (E (J 83 D) D))) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) (E (J 105 D) (E (J 109 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk194 : (State.search 1445 1842 53 3).Closed :=
  checkCertificate_sound cert_chunk194 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk195 : Certificate := (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) (E (J 93 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 125 D) (E (J 129 D) D))) D) (E (J 139 D) (E (J 145 D) D))) D) D) (E (J 175 D) (E (J 183 D) D))) (E (J 193 D) (E (J 205 D) D))) D) D) (E (J 307 D) (E (J 343 D) D))) D) D) (E (J 1115 D) (E (J 2205 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 133 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 2715 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk195 : (State.power 1445 1842 43 1 2).Closed :=
  checkCertificate_sound cert_chunk195 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk196 : Certificate := (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 113 D) (E (J 115 D) D))) D) (E (J 121 D) (E (J 123 D) D))) D) D) (E (J 137 D) (E (J 141 D) D))) (E (J 145 D) (E (J 149 D) D))) D) (E (J 165 D) (E (J 171 D) D))) D) D) (E (J 217 D) (E (J 231 D) D))) (E (J 247 D) (E (J 265 D) D))) D) D) (E (J 465 D) (E (J 555 D) D))) D) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 159 D) D)) D) (E (J 183 D) D)) D) D) (E (J 249 D) D)) (E (J 289 D) D)) D) D) (E (J 637 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk196 : (State.power 1445 1842 41 1 2).Closed :=
  checkCertificate_sound cert_chunk196 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk197 : Certificate := (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) (E (J 113 D) D))) D) (E (J 115 D) (E (J 117 D) D))) (E (J 119 D) (E (J 119 D) D))) D) (E (J 125 D) (E (J 125 D) D))) D) D) D) (E (J 141 D) (E (J 143 D) D))) D) D) (E (J 159 D) (E (J 163 D) D))) D) (E (J 175 D) (E (J 181 D) D))) D) D) (E (J 213 D) (E (J 223 D) D))) (E (J 233 D) (E (J 245 D) D))) D) (E (J 289 D) (E (J 309 D) D))) D) D) (E (J 497 D) (E (J 573 D) D))) (E (J 683 D) (E (J 845 D) D))) D) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) D)) D) D) (E (J 253 D) D)) (E (J 279 D) D)) D) (E (J 363 D) D)) D) D) (E (J 769 D) D)) (E (J 1327 D) D)) D)) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk197 : (State.power 1445 1842 37 1 2).Closed :=
  checkCertificate_sound cert_chunk197 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk198 : Certificate := (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) (E (J 231 D) D))) D) (E (J 245 D) (E (J 251 D) D))) (E (J 257 D) (E (J 263 D) D))) D) (E (J 283 D) (E (J 291 D) D))) (E (J 299 D) (E (J 309 D) D))) D) (E (J 341 D) (E (J 353 D) D))) D) D) D) (E (J 495 D) (E (J 527 D) D))) D) D) (E (J 823 D) (E (J 933 D) D))) D) (E (J 1633 D) (E (J 2203 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 181 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 217 D) D)) D) (E (J 229 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 397 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 989 D) D)) D) D) (E (J 4831 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk198 : (State.power 1445 1842 31 1 2).Closed :=
  checkCertificate_sound cert_chunk198 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk199 : Certificate := (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) (E (J 465 D) D))) D) (E (J 525 D) (E (J 549 D) D))) (E (J 575 D) (E (J 605 D) D))) D) (E (J 727 D) (E (J 779 D) D))) (E (J 843 D) (E (J 919 D) D))) D) (E (J 1279 D) (E (J 1479 D) D))) D) D) D)) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 255 D) D)) D) (E (J 265 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 303 D) D)) (E (J 311 D) D)) D) D) D) D) (E (J 367 D) D)) (E (J 381 D) D)) D) D) (E (J 437 D) D)) D) (E (J 489 D) D)) D) D) D) D) D) D) (E (J 927 D) D)) D) (E (J 1321 D) D)) (E (J 1703 D) D)) D) (E (J 4401 D) D)) (E (J 27137 D) D))) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk199 : (State.power 1445 1842 29 1 2).Closed :=
  checkCertificate_sound cert_chunk199 _ (by decide +kernel)

end OddValuation17
