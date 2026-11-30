import OddValuation17.Certificate128

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1032 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 591 D) D)) D) D) D) (E (J 613 D) D)) D) D) (E (J 633 D) D)) D) (E (J 645 D) D)) (E (J 653 D) D)) D) D) D) D) (E (J 691 D) D)) D) D) (E (J 717 D) D)) D) D) D) D) D) D) (E (J 793 D) D)) D) (E (J 819 D) D)) (E (J 833 D) D)) D) (E (J 863 D) D)) D) D) D) D) D) D) (E (J 997 D) D)) D) D) D) D) (E (J 1133 D) D)) (E (J 1167 D) D)) D) (E (J 1241 D) D)) D) D) (E (J 1377 D) D)) (E (J 1431 D) D)) D) D) (E (J 1627 D) D)) D) D) (E (J 1901 D) D)) D) D) (E (J 2307 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1032 : (State.search 151145 200640 251 2).Closed :=
  checkCertificate_sound cert_chunk1032 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1033 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 3515 4560 59 3) chunk1029) D) D) (S (State.power 3515 4560 53 1 2) chunk1030)) D) D) (E (J 157 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 165205 218880 197 2) chunk1031) D) (E (J 849 D) D)) (E (J 889 D) D)) D) D) D) D) (E (J 1195 D) D)) (E (J 1291 D) D)) D) D) (E (J 1719 D) D)) D) D) (E (J 2663 D) D)) D) (E (J 4359 D) D)) D) D)) (E (J 167 D) D))) D) (E (J 225 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 151145 200640 251 2) chunk1032) D) D) D) D) (E (J 3721 D) D)) (E (J 4271 D) D)) D) D) (E (J 7885 D) D)) D) (E (J 19171 D) D)) (E (J 72191 D) D))) (E (J 257 D) D))) (E (J 301 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1601 D) D)) D) D) (E (J 1723 D) D)) D) D) D) (E (J 1923 D) D)) D) D) (E (J 2115 D) D)) D) (E (J 2271 D) D)) (E (J 2359 D) D)) D) D) D) D) (E (J 2955 D) D)) D) D) (E (J 3511 D) D)) D) D) D) D) D) D) (E (J 6587 D) D)) D) (E (J 8957 D) D)) (E (J 10969 D) D)) D) (E (J 20245 D) D)) D) D)) (E (J 367 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1033 : (State.search 3515 4560 41 3).Closed :=
  checkCertificate_sound cert_chunk1033 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1034 : Certificate := (P (P (P (P (P (S (State.search 95 120 47 4) chunk1014) D) (E (P (S (State.search 4085 5280 47 3) chunk1018) D) (E (P (P (P (P (S (State.search 175655 227160 53 3) chunk1019) D) D) (E (J 103 D) D)) D) D))) (E (P (P (S (State.search 3895 5040 47 3) chunk1023) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 167485 221760 173 2) chunk1024) D) D) (E (J 989 D) D)) D) (E (J 1157 D) D)) D) D) (E (J 1585 D) D)) D) D) (E (J 2635 D) D)) (E (J 3433 D) D)) D) D) D)) (E (J 153 D) D))) (E (P (P (P (P (S (State.search 159695 206760 51 3) chunk1025) D) (E (J 119 D) D)) D) (E (J 155 D) D)) D))) D) (E (P (S (State.search 3515 4560 41 3) chunk1033) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 341 D) D)) D) D) (E (J 469 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P D D) (E (J 523 D) D)) D) D) (E (J 903 D) D)) D) (E (J 1985 D) D)) D)) D)) (E (J 77 (P (P (P (P (P (P (P D D) (E (J 653 D) D)) D) D) (E (J 1377 D) D)) D) (E (J 8131 D) D))) D)) D) (E (J 83 (P (P (P (P (P D D) D) (E (J 1429 D) D)) D) D)) D)) D) D) (E (J 95 (P D (E (J 5849 D) D))) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 269 D) D)) (E (J 385 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1034 : (State.search 95 120 37 4).Closed :=
  checkCertificate_sound cert_chunk1034 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1035 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 169 D) D)) D) (E (J 177 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) (E (J 185 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 257 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1035 : (State.search 2945 3840 107 3).Closed :=
  checkCertificate_sound cert_chunk1035 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1036 : Certificate := (P (P (P (S (State.search 2945 3840 107 3) chunk1035) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 259 D) D)) D) (E (J 283 D) D)) (E (J 297 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) (E (J 273 D) D)) D) (E (J 299 D) D)) (E (J 315 D) D)) D) (E (J 357 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1036 : (State.search 2945 3840 101 3).Closed :=
  checkCertificate_sound cert_chunk1036 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1037 : Certificate := (P (P (P (P (P (P (S (State.search 2945 3840 101 3) chunk1036) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 209 D) D)) D) D) (E (J 223 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) D) (E (J 307 D) D)) D) (E (J 341 D) D)) (E (J 361 D) D)) D) (E (J 417 D) D)) (E (J 453 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) (E (J 199 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) (E (J 223 D) D)) D) D) D) D) (E (J 251 D) D)) (E (J 257 D) D)) D) D) (E (J 281 D) D)) D) (E (J 303 D) D)) D) D) D) D) D) D) (E (J 427 D) D)) D) (E (J 497 D) D)) (E (J 543 D) D)) D) (E (J 673 D) D)) (E (J 773 D) D)) D) (E (J 1125 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1037 : (State.search 2945 3840 89 3).Closed :=
  checkCertificate_sound cert_chunk1037 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1038 : Certificate := (P (P (P (P (P (S (State.search 2945 3840 89 3) chunk1037) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 267 D) D)) (E (J 273 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 325 D) D)) D) D) (E (J 365 D) D)) D) (E (J 399 D) D)) D) D) D) D) D) D) (E (J 653 D) D)) D) (E (J 827 D) D)) (E (J 961 D) D)) D) (E (J 1469 D) D)) (E (J 2041 D) D)) D) (E (J 11649 D) D))) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 211 D) D)) (E (J 213 D) D)) D) (E (J 219 D) D)) (E (J 221 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) (E (J 275 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 319 D) D)) (E (J 327 D) D)) D) D) D) D) (E (J 389 D) D)) (E (J 405 D) D)) D) D) (E (J 467 D) D)) D) (E (J 527 D) D)) D) D) D) D) D) D) (E (J 1075 D) D)) D) (E (J 1647 D) D)) (E (J 2285 D) D)) D) (E (J 12847 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1038 : (State.search 2945 3840 79 3).Closed :=
  checkCertificate_sound cert_chunk1038 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1039 : Certificate := (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 231 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) (E (J 281 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 311 D) D)) (E (J 317 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 365 D) D)) D) (E (J 385 D) D)) D) D) (E (J 423 D) D)) D) D) (E (J 473 D) D)) (E (J 493 D) D)) D) D) D) D) (E (J 647 D) D)) (E (J 693 D) D)) D) D) (E (J 901 D) D)) D) (E (J 1149 D) D)) D) D) D) D) D) D)) (E (J 115 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1039 : (State.power 2945 3840 73 1 2).Closed :=
  checkCertificate_sound cert_chunk1039 _ (by decide +kernel)

end OddValuation17
