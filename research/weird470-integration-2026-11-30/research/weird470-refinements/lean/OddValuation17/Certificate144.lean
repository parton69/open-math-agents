import OddValuation17.Certificate143

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1152 : Certificate := (P (P (P (S (State.search 2465 3240 109 3) chunk1151) (E (J 199 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 573 D) D)) D) D) D) D) D) D) (E (J 629 D) D)) D) D) D) D) (E (J 679 D) D)) (E (J 691 D) D)) D) (E (J 717 D) D)) D) D) (E (J 761 D) D)) (E (J 777 D) D)) D) D) (E (J 831 D) D)) D) D) (E (J 897 D) D)) D) D) (E (J 977 D) D)) D) D) D) D) (E (J 1165 D) D)) (E (J 1215 D) D)) D) D) (E (J 1397 D) D)) D) (E (J 1559 D) D)) (E (J 1659 D) D)) D) (E (J 1909 D) D)) D) D) D) D) D) (E (J 3703 D) D)) D) D) D) D) D)) D)) D) (E (J 215 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 699 D) D)) D) (E (J 721 D) D)) D) D) D) D) D) D) (E (J 811 D) D)) D) D) D) D) (E (J 899 D) D)) (E (J 921 D) D)) D) (E (J 965 D) D)) D) D) (E (J 1047 D) D)) (E (J 1077 D) D)) D) D) (E (J 1185 D) D)) D) D) (E (J 1323 D) D)) D) D) (E (J 1509 D) D)) D) D) D) D) (E (J 2009 D) D)) (E (J 2159 D) D)) D) D) (E (J 2809 D) D)) D) (E (J 3553 D) D)) (E (J 4115 D) D)) D) (E (J 6083 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1152 : (State.search 2465 3240 103 3).Closed :=
  checkCertificate_sound cert_chunk1152 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1153 : Certificate := (P (P (P (S (State.search 2465 3240 103 3) chunk1152) (E (J 223 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 795 D) D)) (E (J 807 D) D)) D) (E (J 835 D) D)) D) D) D) D) D) D) (E (J 961 D) D)) D) D) D) D) (E (J 1085 D) D)) (E (J 1115 D) D)) D) (E (J 1183 D) D)) D) D) (E (J 1307 D) D)) (E (J 1355 D) D)) D) D) (E (J 1531 D) D)) D) D) (E (J 1771 D) D)) D) D) (E (J 2117 D) D)) D) D) D) D) (E (J 3251 D) D)) (E (J 3663 D) D)) D) D) (E (J 6039 D) D)) D) (E (J 10993 D) D)) (E (J 18993 D) D)) D)) D)) D) (E (J 245 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1117 D) D)) D) (E (J 1171 D) D)) (E (J 1199 D) D)) D) (E (J 1263 D) D)) D) D) D) D) D) D) (E (J 1569 D) D)) D) D) D) D) (E (J 1935 D) D)) (E (J 2033 D) D)) D) (E (J 2269 D) D)) D) D) (E (J 2771 D) D)) (E (J 2999 D) D)) D) D) (E (J 4015 D) D)) D) D) (E (J 6227 D) D)) D) D) (E (J 14725 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1153 : (State.search 2465 3240 97 3).Closed :=
  checkCertificate_sound cert_chunk1153 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1154 : Certificate := (P (P (P (P (P (P (P (S (State.search 85 108 37 4) chunk1125) D) D) (S (State.power 85 108 31 1 3) chunk1139)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2465 3240 97 3) chunk1153) D) D) D) (E (J 319 (P (P (P D D) D) D)) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1437 D) (E (J 1961 D) D))) (E (J 3181 D) (E (J 8421 D) D)))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 849 D) D)) D) (E (J 1743 D) D)) D)) (E (J 75 D) D)))) D) D) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 665 D) D)) (E (J 681 D) D)) D) D) (E (J 733 D) D)) D) (E (J 777 D) D)) (E (J 801 D) D)) D) (E (J 855 D) D)) D) D) D) D) D) (E (J 1093 D) D)) D) D) D) D) D) (E (J 1585 D) D)) (E (J 1725 D) D)) D) (E (J 2105 D) D)) (E (J 2377 D) D)) D) D) D) D) (E (J 7527 D) D)) (E (J 13995 D) D)) D)) (E (J 259 D) (E (J 265 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1154 : (State.search 85 108 23 4).Closed :=
  checkCertificate_sound cert_chunk1154 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1155 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 109 D) D)) D) D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 121 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 155 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) (E (J 209 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1155 : (State.search 1445 1842 71 4).Closed :=
  checkCertificate_sound cert_chunk1155 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1156 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 219 D) D)) D) (E (J 253 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 281 D) D)) D) D) (E (J 395 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1156 : (State.search 96815 125256 69 3).Closed :=
  checkCertificate_sound cert_chunk1156 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1157 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 137 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) (E (J 171 D) D)) D) D) D) (E (J 203 D) D)) D) D) (E (J 241 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 207 D) D)) D) D) D) (E (J 255 D) D)) D) D) (E (J 323 D) D)) D) (E (J 401 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) (E (J 207 D) D)) D) (E (J 225 D) D)) D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 473 D) D)) D) D) (E (J 919 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1157 : (State.search 88145 114204 71 3).Closed :=
  checkCertificate_sound cert_chunk1157 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1158 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 149 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 227 D) D)) D) D) (E (J 279 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 391 D) D)) D) (E (J 513 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 205 D) D)) D) (E (J 223 D) D)) (E (J 233 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 335 D) D)) D) D) (E (J 461 D) D)) D) (E (J 637 D) D)) D) D) (E (J 1849 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1158 : (State.search 85255 110520 71 3).Closed :=
  checkCertificate_sound cert_chunk1158 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1159 : Certificate := (P (P (P (P (P (P (S (State.search 1445 1842 71 4) chunk1155) D) (E (S (State.search 96815 125256 69 3) chunk1156) D)) D) D) (E (P (P (P (P (S (State.search 88145 114204 71 3) chunk1157) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 219 D) D)) D) (E (J 237 D) D)) (E (J 249 D) D)) D) (E (J 277 D) D)) D) D) D) (E (J 371 D) D)) D) D) (E (J 529 D) D)) D) (E (J 777 D) D)) D) D) (E (J 3873 D) D))) D)) D) D) D)) (E (P (P (P (P (P (S (State.search 85255 110520 71 3) chunk1158) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 239 D) D)) (E (J 249 D) D)) D) (E (J 273 D) D)) (E (J 289 D) D)) D) (E (J 327 D) D)) D) D) D) (E (J 465 D) D)) D) D) (E (J 745 D) D)) D) (E (J 1353 D) D)) D) D)) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 365 D) D)) (E (J 389 D) D)) D) (E (J 453 D) D)) (E (J 495 D) D)) D) (E (J 619 D) D)) D) D) D) (E (J 1431 D) D)) D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1159 : (State.search 1445 1842 59 4).Closed :=
  checkCertificate_sound cert_chunk1159 _ (by decide +kernel)

end OddValuation17
